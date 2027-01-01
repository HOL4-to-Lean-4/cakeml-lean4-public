import CakeML.CvTranslator.Generated.BackendCv2
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace backend_cv
open HOL
open asm (binop)
open backend_enc_dec (bvi_exp_enc bvl_exp_enc closLang_const_part_enc' closLang_exp_enc clos_known_config_enc clos_known_val_approx_enc ffi_ffiname_enc lab_to_target_shmem_info_num_enc mlstring_enc' source_to_flat_environment_enc source_to_flat_var_name_enc)
open balanced_map (Bin Tip balanced_map)
open basis_cv (cv_misc_tlookup cv_mlint_num_to_str cv_mlint_toChar cv_mlstring_chr_to_str cv_mlstring_strcat cv_sptree_fromAList from_mlstring_mlstring_mlstring)
open closLang (const_part)
open clos_known (config val_approx)
open cv_std (cv_ALL_DISTINCT cv_SNOC cv_delete cv_difference cv_lrnext cv_mk_BN cv_mk_BS cv_oEL cv_toAList cv_union list_mapi)
open data_to_word (Bitwise Carried adjust_var word_op_type)
open ffi (ffiname)
open labLang (line sec)
open lab_filter (not_skip)
open lab_to_target (line_get_zero_labs_acc sec_get_zero_labs_acc shmem_info_num)
open misc (app_list)
open mlstring (implode mlstring)
open num_list_enc_dec (char_enc list_enc mlstring_enc num_enc option_enc prod_enc spt_enc' spt_enc'' sum_enc unit_enc)
open num_tree_enc_dec (chr_enc' list_enc' num_enc' num_tree option_enc')
open reg_alloc (Branch Delta Set clash_tree is_phy_var)
open semanticPrimitives (ExnStamp TypeStamp stamp)
open source_cv (from_namespace_namespace_id)
open source_to_flat (environment var_name)
open sptree (lookup mapi mapi0 toAList wf)
open stackLang (store_name)
open to_data_cv (cv_integer_ABS cv_misc_lookup_any cv_namespace_alist_to_ns cv_namespace_nsAppend cv_namespace_nsEmpty cv_namespace_nsLift cv_namespace_nsLookup cv_namespace_nsOpen cv_namespace_nsSing from_asm_asm_binop from_stackLang_stackLang_store_name)
open word_alloc (heu_max total_colour)
open word_copy (copy_state lookup_eq)
open word_cse (canonicalRegs keep_data knowledge)


/- HOL4: ∀cv.
    cv_export_preamble cv =
    cv$Pair
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 47)
            (cv$Pair (cv$Num 42)
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 80)
                     (cv$Pair (cv$Num 114)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 112)
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 99)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 115)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 114)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 116)
                                                            (cv$Pair (cv$Num 111)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 103)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 116)
                                                                           (cv$Pair (cv$Num 32)
                                                                              (cv$Pair (cv$Num 97)
                                                                                 (cv$Pair (cv$Num 114)
                                                                                    (cv$Pair (cv$Num 111)
                                                                                       (cv$Pair (cv$Num 117)
                                                                                          (cv$Pair (cv$Num 110)
                                                                                             (cv$Pair (cv$Num 100)
                                                                                                (cv$Pair (cv$Num 32)
                                                                                                   (cv$Pair (cv$Num 77)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 97)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 99)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  32)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     79)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        83)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           44)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              32)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 87)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    105)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       110)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          100)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             111)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                119)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   115)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      44)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         32)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            97)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               110)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  100)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     32)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        76)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           105)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              110)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 117)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    120)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       32)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          100)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             105)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                102)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   102)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      101)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         114)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            101)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               110)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  99)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     101)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        115)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           32)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              105)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 110)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    32)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       110)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          97)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             109)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                105)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   110)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      103)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         32)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            97)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               110)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  100)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     32)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        99)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           97)
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              108)
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 108)
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    105)
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       110)
                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          103)
                                                                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                                                                             32)
                                                                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                99)
                                                                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                                                                   111)
                                                                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                                                                      110)
                                                                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                                                                         118)
                                                                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                                                                            101)
                                                                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                                                                               110)
                                                                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                                                                  116)
                                                                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                                                                     105)
                                                                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                                                                        111)
                                                                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                                                                           110)
                                                                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                                                                              115)
                                                                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                                                                 32)
                                                                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                                                                    42)
                                                                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                                                                       47)
                                                                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                                                                          10)
                                                                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                                                                          0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 10) (cv$Num 0)))
         (cv$Pair
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 35)
                  (cv$Pair (cv$Num 105)
                     (cv$Pair (cv$Num 102)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 100)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 102)
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 110)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 40)
                                                   (cv$Pair (cv$Num 95)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 65)
                                                            (cv$Pair (cv$Num 80)
                                                               (cv$Pair (cv$Num 80)
                                                                  (cv$Pair (cv$Num 76)
                                                                     (cv$Pair (cv$Num 69)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 95)
                                                                              (cv$Pair (cv$Num 41)
                                                                                 (cv$Pair (cv$Num 10) (cv$Num 0)))))))))))))))))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 35)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 100)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 102)
                                 (cv$Pair (cv$Num 105)
                                    (cv$Pair (cv$Num 110)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 32)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 99)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 40)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 41)
                                                                     (cv$Pair (cv$Num 32)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 35)
                                                                              (cv$Pair (cv$Num 35)
                                                                                 (cv$Pair (cv$Num 115)
                                                                                    (cv$Pair (cv$Num 10) (cv$Num 0)))))))))))))))))))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 35)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 108)
                              (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 10) (cv$Num 0))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 35)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 102)
                                       (cv$Pair (cv$Num 105)
                                          (cv$Pair (cv$Num 110)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 100)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 108)
                                                                  (cv$Pair (cv$Num 40)
                                                                     (cv$Pair (cv$Num 115)
                                                                        (cv$Pair (cv$Num 41)
                                                                           (cv$Pair (cv$Num 32)
                                                                              (cv$Pair (cv$Num 115)
                                                                                 (cv$Pair (cv$Num 10) (cv$Num 0))))))))))))))))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 35)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 110)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 10) (cv$Num 0)))))))))
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 10) (cv$Num 0)))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 35)
                                    (cv$Pair (cv$Num 105)
                                       (cv$Pair (cv$Num 102)
                                          (cv$Pair (cv$Num 32)
                                             (cv$Pair (cv$Num 100)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 105)
                                                         (cv$Pair (cv$Num 110)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 100)
                                                                  (cv$Pair (cv$Num 40)
                                                                     (cv$Pair (cv$Num 95)
                                                                        (cv$Pair (cv$Num 95)
                                                                           (cv$Pair (cv$Num 65)
                                                                              (cv$Pair (cv$Num 80)
                                                                                 (cv$Pair (cv$Num 80)
                                                                                    (cv$Pair (cv$Num 76)
                                                                                       (cv$Pair (cv$Num 69)
                                                                                          (cv$Pair (cv$Num 95)
                                                                                             (cv$Pair (cv$Num 95)
                                                                                                (cv$Pair (cv$Num 41)
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Num 0)))))))))))))))))))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 35)
                                       (cv$Pair (cv$Num 32)
                                          (cv$Pair (cv$Num 100)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 102)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 32)
                                                               (cv$Pair (cv$Num 119)
                                                                  (cv$Pair (cv$Num 99)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 99)
                                                                              (cv$Pair (cv$Num 108)
                                                                                 (cv$Pair (cv$Num 40)
                                                                                    (cv$Pair (cv$Num 115)
                                                                                       (cv$Pair (cv$Num 41)
                                                                                          (cv$Pair (cv$Num 32)
                                                                                             (cv$Pair (cv$Num 95)
                                                                                                (cv$Pair (cv$Num 35)
                                                                                                   (cv$Pair (cv$Num 35)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 115)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 10)
                                                                                                            (cv$Num 0))))))))))))))))))))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 35)
                                          (cv$Pair (cv$Num 101)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 102)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 100)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 102)
                                                                  (cv$Pair (cv$Num 105)
                                                                     (cv$Pair (cv$Num 110)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 100)
                                                                              (cv$Pair (cv$Num 40)
                                                                                 (cv$Pair (cv$Num 95)
                                                                                    (cv$Pair (cv$Num 95)
                                                                                       (cv$Pair (cv$Num 87)
                                                                                          (cv$Pair (cv$Num 73)
                                                                                             (cv$Pair (cv$Num 78)
                                                                                                (cv$Pair (cv$Num 51)
                                                                                                   (cv$Pair (cv$Num 50)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 41)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 10)
                                                                                                            (cv$Num 0)))))))))))))))))))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 35)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 102)
                                                         (cv$Pair (cv$Num 105)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 32)
                                                                     (cv$Pair (cv$Num 119)
                                                                        (cv$Pair (cv$Num 99)
                                                                           (cv$Pair (cv$Num 100)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 99)
                                                                                    (cv$Pair (cv$Num 108)
                                                                                       (cv$Pair (cv$Num 40)
                                                                                          (cv$Pair (cv$Num 115)
                                                                                             (cv$Pair (cv$Num 41)
                                                                                                (cv$Pair (cv$Num 32)
                                                                                                   (cv$Pair (cv$Num 119)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 105)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 110)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  100)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     111)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        119)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           115)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              95)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 35)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    35)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       115)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          10)
                                                                                                                                       (cv$Num
                                                                                                                                          0)))))))))))))))))))))))))))))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 35)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 115)
                                                         (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 10) (cv$Num 0))))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 35)
                                                   (cv$Pair (cv$Num 32)
                                                      (cv$Pair (cv$Num 100)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 102)
                                                               (cv$Pair (cv$Num 105)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 32)
                                                                           (cv$Pair (cv$Num 119)
                                                                              (cv$Pair (cv$Num 99)
                                                                                 (cv$Pair (cv$Num 100)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 99)
                                                                                          (cv$Pair (cv$Num 108)
                                                                                             (cv$Pair (cv$Num 40)
                                                                                                (cv$Pair (cv$Num 115)
                                                                                                   (cv$Pair (cv$Num 41)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 32)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 115)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  10)
                                                                                                               (cv$Num 0)))))))))))))))))))))))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 35)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 110)
                                                            (cv$Pair (cv$Num 100)
                                                               (cv$Pair (cv$Num 105)
                                                                  (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 10) (cv$Num 0)))))))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 10) (cv$Num 0)))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 35)
                                                            (cv$Pair (cv$Num 105)
                                                               (cv$Pair (cv$Num 102)
                                                                  (cv$Pair (cv$Num 32)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 102)
                                                                              (cv$Pair (cv$Num 105)
                                                                                 (cv$Pair (cv$Num 110)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 100)
                                                                                          (cv$Pair (cv$Num 40)
                                                                                             (cv$Pair (cv$Num 95)
                                                                                                (cv$Pair (cv$Num 95)
                                                                                                   (cv$Pair (cv$Num 65)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 80)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 80)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  76)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     69)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        95)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           95)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              41)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 10)
                                                                                                                              (cv$Num
                                                                                                                                 0)))))))))))))))))))))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 35)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 100)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 102)
                                                                           (cv$Pair (cv$Num 105)
                                                                              (cv$Pair (cv$Num 110)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 32)
                                                                                       (cv$Pair (cv$Num 119)
                                                                                          (cv$Pair (cv$Num 99)
                                                                                             (cv$Pair (cv$Num 109)
                                                                                                (cv$Pair (cv$Num 108)
                                                                                                   (cv$Pair (cv$Num 40)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 115)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 41)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  32)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     115)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        10)
                                                                                                                     (cv$Num
                                                                                                                        0)))))))))))))))))))))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 35)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 108)
                                                                        (cv$Pair (cv$Num 105)
                                                                           (cv$Pair (cv$Num 102)
                                                                              (cv$Pair (cv$Num 32)
                                                                                 (cv$Pair (cv$Num 100)
                                                                                    (cv$Pair (cv$Num 101)
                                                                                       (cv$Pair (cv$Num 102)
                                                                                          (cv$Pair (cv$Num 105)
                                                                                             (cv$Pair (cv$Num 110)
                                                                                                (cv$Pair (cv$Num 101)
                                                                                                   (cv$Pair (cv$Num 100)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 40)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 95)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  95)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     87)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        73)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           78)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              51)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 50)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    41)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       10)
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))))))))))))))))))))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Num 35)
                                                                     (cv$Pair (cv$Num 32)
                                                                        (cv$Pair (cv$Num 100)
                                                                           (cv$Pair (cv$Num 101)
                                                                              (cv$Pair (cv$Num 102)
                                                                                 (cv$Pair (cv$Num 105)
                                                                                    (cv$Pair (cv$Num 110)
                                                                                       (cv$Pair (cv$Num 101)
                                                                                          (cv$Pair (cv$Num 32)
                                                                                             (cv$Pair (cv$Num 119)
                                                                                                (cv$Pair (cv$Num 99)
                                                                                                   (cv$Pair (cv$Num 109)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 108)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 40)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  115)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     41)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        32)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           119)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              105)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 110)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    100)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       111)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          119)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             115)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                95)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   35)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      35)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         115)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            10)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))))))))))))))))))))))))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 35)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 108)
                                                                              (cv$Pair (cv$Num 115)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 10) (cv$Num 0))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Num 35)
                                                                           (cv$Pair (cv$Num 32)
                                                                              (cv$Pair (cv$Num 100)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 102)
                                                                                       (cv$Pair (cv$Num 105)
                                                                                          (cv$Pair (cv$Num 110)
                                                                                             (cv$Pair (cv$Num 101)
                                                                                                (cv$Pair (cv$Num 32)
                                                                                                   (cv$Pair (cv$Num 119)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 99)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 109)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  108)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     40)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        115)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           41)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              32)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 115)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Num
                                                                                                                                    0)))))))))))))))))))))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 35)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 110)
                                                                                    (cv$Pair (cv$Num 100)
                                                                                       (cv$Pair (cv$Num 105)
                                                                                          (cv$Pair (cv$Num 102)
                                                                                             (cv$Pair (cv$Num 10)
                                                                                                (cv$Num 0)))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 10) (cv$Num 0)))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 35)
                                                                                    (cv$Pair (cv$Num 105)
                                                                                       (cv$Pair (cv$Num 102)
                                                                                          (cv$Pair (cv$Num 32)
                                                                                             (cv$Pair (cv$Num 100)
                                                                                                (cv$Pair (cv$Num 101)
                                                                                                   (cv$Pair (cv$Num 102)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 105)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 110)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  101)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     100)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        40)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           95)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              95)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 65)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    80)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       80)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          76)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             69)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                95)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   95)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      41)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         10)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))))))))))))))))))))))))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 46)
                                                                                       (cv$Pair (cv$Num 109)
                                                                                          (cv$Pair (cv$Num 97)
                                                                                             (cv$Pair (cv$Num 99)
                                                                                                (cv$Pair (cv$Num 114)
                                                                                                   (cv$Pair (cv$Num 111)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 32)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 95)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  109)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     97)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        107)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           101)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              115)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 121)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    109)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       32)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          110)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             97)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                109)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   101)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      44)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         32)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            98)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               97)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  115)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     101)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        44)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           32)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              108)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 101)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    110)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       10)
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0))))))))))))))))))))))))))))))))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair (cv$Num 46)
                                                                                          (cv$Pair (cv$Num 115)
                                                                                             (cv$Pair (cv$Num 101)
                                                                                                (cv$Pair (cv$Num 116)
                                                                                                   (cv$Pair (cv$Num 32)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 92)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 110)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  97)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     109)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        101)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           44)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              32)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 99)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    97)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       107)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          101)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             95)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                109)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   97)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      105)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         110)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            43)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               92)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  98)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     97)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        115)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           101)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              10)
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0))))))))))))))))))))))))))))))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair (cv$Num 46)
                                                                                             (cv$Pair (cv$Num 101)
                                                                                                (cv$Pair (cv$Num 110)
                                                                                                   (cv$Pair (cv$Num 100)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 109)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 10)
                                                                                                            (cv$Num 0))))))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 35)
                                                                                                (cv$Pair (cv$Num 32)
                                                                                                   (cv$Pair (cv$Num 100)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 101)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 102)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  105)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     110)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        101)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           32)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              109)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 97)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    107)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       101)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          115)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             121)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                109)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   40)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      110)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         97)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            109)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               101)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  44)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     98)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        97)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           115)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              101)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 44)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    108)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       101)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          110)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             41)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                32)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   95)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      109)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         97)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            107)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               101)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  115)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     121)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        109)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           32)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              110)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 97)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    109)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       101)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          44)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             32)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                98)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   97)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      115)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         101)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            44)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               32)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  108)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     101)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        110)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           10)
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 35)
                                                                                                   (cv$Pair (cv$Num 101)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 108)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 105)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  102)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     32)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        100)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           101)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              102)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 105)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    110)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       101)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          100)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             40)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                95)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   95)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      87)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         73)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            78)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               51)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  50)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     41)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        10)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)))))))))))))))))))))))))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair (cv$Num 46)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 109)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 97)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  99)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     114)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        111)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           32)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              95)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 109)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    97)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       107)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          101)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             115)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                121)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   109)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      32)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         110)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            97)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               109)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  101)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     44)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           98)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              97)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 115)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    101)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       44)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          32)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             108)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                101)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   110)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      10)
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      0))))))))))))))))))))))))))))))))))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 46)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 115)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  101)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     116)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        32)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           92)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              110)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 97)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    109)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       101)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          44)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             32)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                99)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   97)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      107)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         101)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            95)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               109)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  97)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     105)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        110)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           43)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              92)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 98)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    97)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       115)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          101)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             10)
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0))))))))))))))))))))))))))))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 46)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  101)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     110)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        100)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           109)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Num
                                                                                                                              0))))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  35)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     32)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        100)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           101)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              102)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 105)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    110)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       101)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          32)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             109)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                97)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   107)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      101)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         115)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            121)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               109)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  40)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     110)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        97)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           109)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              101)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 44)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    98)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       97)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          115)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             101)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                44)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   108)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      101)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         110)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            41)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               32)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  95)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     109)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        97)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           107)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 115)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    121)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       109)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          32)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             110)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                97)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   109)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      101)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         44)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            32)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               98)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  97)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     115)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        101)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           44)
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              32)
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 108)
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    101)
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       110)
                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          10)
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     35)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        101)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           108)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              115)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 101)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Num
                                                                                                                                    0))))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        46)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           109)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              97)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 99)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    114)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       111)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          32)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             95)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                109)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   97)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      107)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         101)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            115)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               121)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  109)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     32)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        110)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           97)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              109)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 101)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    44)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       32)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          98)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             97)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                115)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   101)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      44)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         32)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            108)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               101)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  110)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     10)
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     0))))))))))))))))))))))))))))))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           46)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              108)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 111)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    99)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       97)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          108)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             32)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                92)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   110)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      97)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         109)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            101)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               10)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))))))))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              46)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 115)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    101)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       116)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          32)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             92)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                110)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   97)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      109)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         101)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            44)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               32)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  99)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     97)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        107)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           101)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              95)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 109)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    97)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       105)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          110)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             43)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                92)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   98)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      97)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         115)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            101)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               10)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0))))))))))))))))))))))))))))))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 46)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    115)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       105)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          122)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             101)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                32)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   92)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      110)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         97)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            109)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               101)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  44)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     32)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        92)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           108)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              101)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 110)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    10)
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0))))))))))))))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    46)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       116)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          121)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             112)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                101)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   32)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      92)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         110)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            97)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               109)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  101)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     44)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           102)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              117)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 110)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    99)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       116)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          105)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             111)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                110)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   10)
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   0))))))))))))))))))))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    0)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       46)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          101)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             110)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                100)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   109)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      10)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))))))))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          35)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             32)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                100)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   101)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      102)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         105)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            110)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               101)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  32)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     109)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        97)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           107)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              101)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 115)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    121)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       109)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          40)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             110)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                97)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   109)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      101)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         44)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            98)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               97)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  115)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     101)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        44)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           108)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 110)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    41)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       32)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          95)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             109)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                97)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   107)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      101)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         115)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            121)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               109)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  32)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     110)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        97)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           109)
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 44)
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    32)
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       98)
                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          97)
                                                                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                                                                             115)
                                                                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                101)
                                                                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                                                                   44)
                                                                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                                                                      32)
                                                                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                                                                         108)
                                                                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                                                                            101)
                                                                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                                                                               110)
                                                                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                                                                  10)
                                                                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                                                                  0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             35)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                101)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   110)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      100)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         105)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            102)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               10)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Num
                                                                                                                                                0)))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   35)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      100)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         101)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            102)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               105)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  110)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     101)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           68)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              65)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 84)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    65)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       95)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          66)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             85)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                70)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   70)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      69)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         82)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            95)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               83)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  73)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     90)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        69)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           32)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              49)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 54)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    55)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       55)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          55)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             50)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                49)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   54)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      10)
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      0))))))))))))))))))))))))))))))))))))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      35)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         100)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            101)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               102)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  105)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     110)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        101)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           32)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              67)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 79)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    68)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       69)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          95)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             66)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                85)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   70)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      70)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         69)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            82)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               95)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  83)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     73)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        90)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           69)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              32)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 32)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    53)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       50)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          52)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             50)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                56)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   56)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      48)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         10)
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         0))))))))))))))))))))))))))))))))))))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         10)
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            32)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               32)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  32)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     32)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           46)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              102)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 105)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    108)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       101)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          32)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             32)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                32)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   32)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      32)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         32)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            32)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               32)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  34)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     99)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        97)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           107)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 46)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    83)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       34)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          10)
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          0)))))))))))))))))))))))))))))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               10)
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)))
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  47)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     42)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           84)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              104)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 101)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    32)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       103)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          101)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             110)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                101)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   114)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      97)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         116)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            101)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               100)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  32)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     99)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        111)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           100)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 32)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    100)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       111)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          101)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             115)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                32)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   110)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      111)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         116)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            32)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               110)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  101)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     101)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        100)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           32)
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              97)
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 110)
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    32)
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       101)
                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          120)
                                                                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                                                                             101)
                                                                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                99)
                                                                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                                                                   117)
                                                                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                                                                      116)
                                                                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                                                                         97)
                                                                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                                                                            98)
                                                                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                                                                               108)
                                                                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                                                                  101)
                                                                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                                                                     32)
                                                                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                                                                        115)
                                                                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                                                                           116)
                                                                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                                                                              97)
                                                                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                                                                 99)
                                                                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                                                                    107)
                                                                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                                                                       32)
                                                                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                                                                          42)
                                                                                                                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                                                                                                                             47)
                                                                                                                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                                                                10)
                                                                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                                                                0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     35)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        105)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           102)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              32)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 100)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    101)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       102)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          105)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             110)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                101)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   100)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      40)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         95)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            95)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               69)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  76)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     70)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        95)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           95)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              41)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 10)
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 0)))))))))))))))))))))))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        32)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           32)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              32)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 32)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    32)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       46)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          115)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             101)
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                99)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   116)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      105)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         111)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            110)
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               32)
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  46)
                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                     110)
                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                        111)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                           116)
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              101)
                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                 46)
                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                    71)
                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                       78)
                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                          85)
                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                             45)
                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                115)
                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                   116)
                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                      97)
                                                                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                                                                         99)
                                                                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                                                                            107)
                                                                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                                                                               44)
                                                                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                                                                  34)
                                                                                                                                                                                                                                                               (cv$Pair
                                                                                                                                                                                                                                                                  (cv$Num
                                                                                                                                                                                                                                                                     34)
                                                                                                                                                                                                                                                                  (cv$Pair
                                                                                                                                                                                                                                                                     (cv$Num
                                                                                                                                                                                                                                                                        44)
                                                                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                                                                        (cv$Num
                                                                                                                                                                                                                                                                           37)
                                                                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                                                                              112)
                                                                                                                                                                                                                                                                           (cv$Pair
                                                                                                                                                                                                                                                                              (cv$Num
                                                                                                                                                                                                                                                                                 114)
                                                                                                                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                                                                                                                    111)
                                                                                                                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                                                                                                                       103)
                                                                                                                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                                                                                                                          98)
                                                                                                                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                                                                                                                             105)
                                                                                                                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                                                                                                                116)
                                                                                                                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                                                                                                                   115)
                                                                                                                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                                                                      10)
                                                                                                                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                                                                                                                      0)))))))))))))))))))))))))))))))))))))))))))))
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           35)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              101)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 110)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    100)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       105)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          102)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             10)
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             0)))))))))
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              10)
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              0)))
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)))))))))))))))))))))))))))))))))))))))))))))))))))))) -/
def cv_export_preamble (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair
    (HOL.cv.Pair (HOL.cv.Num 0)
      (HOL.cv.Pair (HOL.cv.Num 47)
        (HOL.cv.Pair (HOL.cv.Num 42)
          (HOL.cv.Pair (HOL.cv.Num 32)
            (HOL.cv.Pair (HOL.cv.Num 80)
              (HOL.cv.Pair (HOL.cv.Num 114)
                (HOL.cv.Pair (HOL.cv.Num 101)
                  (HOL.cv.Pair (HOL.cv.Num 112)
                    (HOL.cv.Pair (HOL.cv.Num 114)
                      (HOL.cv.Pair (HOL.cv.Num 111)
                        (HOL.cv.Pair (HOL.cv.Num 99)
                          (HOL.cv.Pair (HOL.cv.Num 101)
                            (HOL.cv.Pair (HOL.cv.Num 115)
                              (HOL.cv.Pair (HOL.cv.Num 115)
                                (HOL.cv.Pair (HOL.cv.Num 111)
                                  (HOL.cv.Pair (HOL.cv.Num 114)
                                    (HOL.cv.Pair (HOL.cv.Num 32)
                                      (HOL.cv.Pair (HOL.cv.Num 116)
                                        (HOL.cv.Pair (HOL.cv.Num 111)
                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                            (HOL.cv.Pair (HOL.cv.Num 103)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 116)
                                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                                    (HOL.cv.Pair (HOL.cv.Num 97)
                                                      (HOL.cv.Pair (HOL.cv.Num 114)
                                                        (HOL.cv.Pair (HOL.cv.Num 111)
                                                          (HOL.cv.Pair (HOL.cv.Num 117)
                                                            (HOL.cv.Pair (HOL.cv.Num 110)
                                                              (HOL.cv.Pair (HOL.cv.Num 100)
                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                  (HOL.cv.Pair (HOL.cv.Num 77)
                                                                    (HOL.cv.Pair (HOL.cv.Num 97)
                                                                      (HOL.cv.Pair (HOL.cv.Num 99)
                                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                                          (HOL.cv.Pair (HOL.cv.Num 79)
                                                                            (HOL.cv.Pair (HOL.cv.Num 83)
                                                                              (HOL.cv.Pair (HOL.cv.Num 44)
                                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 87)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 111)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 119)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 115)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 44)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 32)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 97)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 110)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            100)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              32)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                76)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  105)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    110)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      117)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        120)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          32)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            100)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              105)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                102)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  102)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    101)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      114)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        101)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          110)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            99)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              101)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                115)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  32)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    105)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      110)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        32)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          110)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            97)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              109)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                105)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  110)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    103)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      32)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        97)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          110)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            100)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              32)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                99)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  97)
                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                    108)
                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                      108)
                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                        105)
                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                          110)
                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            103)
                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                              32)
                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                99)
                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                  111)
                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                    110)
                                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                                      118)
                                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                                        101)
                                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                                          110)
                                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                            116)
                                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                                              105)
                                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                                111)
                                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                                  110)
                                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                                    115)
                                                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                                                      32)
                                                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                                                        42)
                                                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                                                          47)
                                                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                                            10)
                                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                                            0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Num 35)
            (HOL.cv.Pair (HOL.cv.Num 105)
              (HOL.cv.Pair (HOL.cv.Num 102)
                (HOL.cv.Pair (HOL.cv.Num 32)
                  (HOL.cv.Pair (HOL.cv.Num 100)
                    (HOL.cv.Pair (HOL.cv.Num 101)
                      (HOL.cv.Pair (HOL.cv.Num 102)
                        (HOL.cv.Pair (HOL.cv.Num 105)
                          (HOL.cv.Pair (HOL.cv.Num 110)
                            (HOL.cv.Pair (HOL.cv.Num 101)
                              (HOL.cv.Pair (HOL.cv.Num 100)
                                (HOL.cv.Pair (HOL.cv.Num 40)
                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                    (HOL.cv.Pair (HOL.cv.Num 95)
                                      (HOL.cv.Pair (HOL.cv.Num 65)
                                        (HOL.cv.Pair (HOL.cv.Num 80)
                                          (HOL.cv.Pair (HOL.cv.Num 80)
                                            (HOL.cv.Pair (HOL.cv.Num 76)
                                              (HOL.cv.Pair (HOL.cv.Num 69)
                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                                    (HOL.cv.Pair (HOL.cv.Num 41)
                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                        (HOL.cv.Num 0)))))))))))))))))))))))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (HOL.cv.Num 35)
              (HOL.cv.Pair (HOL.cv.Num 32)
                (HOL.cv.Pair (HOL.cv.Num 100)
                  (HOL.cv.Pair (HOL.cv.Num 101)
                    (HOL.cv.Pair (HOL.cv.Num 102)
                      (HOL.cv.Pair (HOL.cv.Num 105)
                        (HOL.cv.Pair (HOL.cv.Num 110)
                          (HOL.cv.Pair (HOL.cv.Num 101)
                            (HOL.cv.Pair (HOL.cv.Num 32)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 100)
                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                      (HOL.cv.Pair (HOL.cv.Num 108)
                                        (HOL.cv.Pair (HOL.cv.Num 40)
                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                            (HOL.cv.Pair (HOL.cv.Num 41)
                                              (HOL.cv.Pair (HOL.cv.Num 32)
                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                  (HOL.cv.Pair (HOL.cv.Num 35)
                                                    (HOL.cv.Pair (HOL.cv.Num 35)
                                                      (HOL.cv.Pair (HOL.cv.Num 115)
                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                          (HOL.cv.Num 0)))))))))))))))))))))))))
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 35)
                (HOL.cv.Pair (HOL.cv.Num 101)
                  (HOL.cv.Pair (HOL.cv.Num 108)
                    (HOL.cv.Pair (HOL.cv.Num 115)
                      (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 35)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 100)
                      (HOL.cv.Pair (HOL.cv.Num 101)
                        (HOL.cv.Pair (HOL.cv.Num 102)
                          (HOL.cv.Pair (HOL.cv.Num 105)
                            (HOL.cv.Pair (HOL.cv.Num 110)
                              (HOL.cv.Pair (HOL.cv.Num 101)
                                (HOL.cv.Pair (HOL.cv.Num 32)
                                  (HOL.cv.Pair (HOL.cv.Num 99)
                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                        (HOL.cv.Pair (HOL.cv.Num 99)
                                          (HOL.cv.Pair (HOL.cv.Num 108)
                                            (HOL.cv.Pair (HOL.cv.Num 40)
                                              (HOL.cv.Pair (HOL.cv.Num 115)
                                                (HOL.cv.Pair (HOL.cv.Num 41)
                                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                      (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))))))))))))))))
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 35)
                    (HOL.cv.Pair (HOL.cv.Num 101)
                      (HOL.cv.Pair (HOL.cv.Num 110)
                        (HOL.cv.Pair (HOL.cv.Num 100)
                          (HOL.cv.Pair (HOL.cv.Num 105)
                            (HOL.cv.Pair (HOL.cv.Num 102) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))
                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 0)
                      (HOL.cv.Pair (HOL.cv.Num 35)
                        (HOL.cv.Pair (HOL.cv.Num 105)
                          (HOL.cv.Pair (HOL.cv.Num 102)
                            (HOL.cv.Pair (HOL.cv.Num 32)
                              (HOL.cv.Pair (HOL.cv.Num 100)
                                (HOL.cv.Pair (HOL.cv.Num 101)
                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                            (HOL.cv.Pair (HOL.cv.Num 40)
                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                  (HOL.cv.Pair (HOL.cv.Num 65)
                                                    (HOL.cv.Pair (HOL.cv.Num 80)
                                                      (HOL.cv.Pair (HOL.cv.Num 80)
                                                        (HOL.cv.Pair (HOL.cv.Num 76)
                                                          (HOL.cv.Pair (HOL.cv.Num 69)
                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                (HOL.cv.Pair (HOL.cv.Num 41)
                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                    (HOL.cv.Num 0)))))))))))))))))))))))))
                    (HOL.cv.Pair
                      (HOL.cv.Pair (HOL.cv.Num 0)
                        (HOL.cv.Pair (HOL.cv.Num 35)
                          (HOL.cv.Pair (HOL.cv.Num 32)
                            (HOL.cv.Pair (HOL.cv.Num 100)
                              (HOL.cv.Pair (HOL.cv.Num 101)
                                (HOL.cv.Pair (HOL.cv.Num 102)
                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                          (HOL.cv.Pair (HOL.cv.Num 119)
                                            (HOL.cv.Pair (HOL.cv.Num 99)
                                              (HOL.cv.Pair (HOL.cv.Num 100)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 99)
                                                    (HOL.cv.Pair (HOL.cv.Num 108)
                                                      (HOL.cv.Pair (HOL.cv.Num 40)
                                                        (HOL.cv.Pair (HOL.cv.Num 115)
                                                          (HOL.cv.Pair (HOL.cv.Num 41)
                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                (HOL.cv.Pair (HOL.cv.Num 35)
                                                                  (HOL.cv.Pair (HOL.cv.Num 35)
                                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                                        (HOL.cv.Num 0))))))))))))))))))))))))))
                      (HOL.cv.Pair
                        (HOL.cv.Pair (HOL.cv.Num 0)
                          (HOL.cv.Pair (HOL.cv.Num 35)
                            (HOL.cv.Pair (HOL.cv.Num 101)
                              (HOL.cv.Pair (HOL.cv.Num 108)
                                (HOL.cv.Pair (HOL.cv.Num 105)
                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                    (HOL.cv.Pair (HOL.cv.Num 32)
                                      (HOL.cv.Pair (HOL.cv.Num 100)
                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                            (HOL.cv.Pair (HOL.cv.Num 105)
                                              (HOL.cv.Pair (HOL.cv.Num 110)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                                    (HOL.cv.Pair (HOL.cv.Num 40)
                                                      (HOL.cv.Pair (HOL.cv.Num 95)
                                                        (HOL.cv.Pair (HOL.cv.Num 95)
                                                          (HOL.cv.Pair (HOL.cv.Num 87)
                                                            (HOL.cv.Pair (HOL.cv.Num 73)
                                                              (HOL.cv.Pair (HOL.cv.Num 78)
                                                                (HOL.cv.Pair (HOL.cv.Num 51)
                                                                  (HOL.cv.Pair (HOL.cv.Num 50)
                                                                    (HOL.cv.Pair (HOL.cv.Num 41)
                                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                                        (HOL.cv.Num 0)))))))))))))))))))))))))
                        (HOL.cv.Pair
                          (HOL.cv.Pair (HOL.cv.Num 0)
                            (HOL.cv.Pair (HOL.cv.Num 35)
                              (HOL.cv.Pair (HOL.cv.Num 32)
                                (HOL.cv.Pair (HOL.cv.Num 100)
                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                    (HOL.cv.Pair (HOL.cv.Num 102)
                                      (HOL.cv.Pair (HOL.cv.Num 105)
                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                              (HOL.cv.Pair (HOL.cv.Num 119)
                                                (HOL.cv.Pair (HOL.cv.Num 99)
                                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                      (HOL.cv.Pair (HOL.cv.Num 99)
                                                        (HOL.cv.Pair (HOL.cv.Num 108)
                                                          (HOL.cv.Pair (HOL.cv.Num 40)
                                                            (HOL.cv.Pair (HOL.cv.Num 115)
                                                              (HOL.cv.Pair (HOL.cv.Num 41)
                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                  (HOL.cv.Pair (HOL.cv.Num 119)
                                                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                                                          (HOL.cv.Pair (HOL.cv.Num 111)
                                                                            (HOL.cv.Pair (HOL.cv.Num 119)
                                                                              (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 35)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 35)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                          (HOL.cv.Num
                                                                                            0)))))))))))))))))))))))))))))))))
                          (HOL.cv.Pair
                            (HOL.cv.Pair (HOL.cv.Num 0)
                              (HOL.cv.Pair (HOL.cv.Num 35)
                                (HOL.cv.Pair (HOL.cv.Num 101)
                                  (HOL.cv.Pair (HOL.cv.Num 108)
                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                      (HOL.cv.Pair (HOL.cv.Num 101) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))
                            (HOL.cv.Pair
                              (HOL.cv.Pair (HOL.cv.Num 0)
                                (HOL.cv.Pair (HOL.cv.Num 35)
                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                        (HOL.cv.Pair (HOL.cv.Num 102)
                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                            (HOL.cv.Pair (HOL.cv.Num 110)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                  (HOL.cv.Pair (HOL.cv.Num 119)
                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                      (HOL.cv.Pair (HOL.cv.Num 100)
                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                                            (HOL.cv.Pair (HOL.cv.Num 108)
                                                              (HOL.cv.Pair (HOL.cv.Num 40)
                                                                (HOL.cv.Pair (HOL.cv.Num 115)
                                                                  (HOL.cv.Pair (HOL.cv.Num 41)
                                                                    (HOL.cv.Pair (HOL.cv.Num 32)
                                                                      (HOL.cv.Pair (HOL.cv.Num 115)
                                                                        (HOL.cv.Pair (HOL.cv.Num 10)
                                                                          (HOL.cv.Num 0)))))))))))))))))))))))
                              (HOL.cv.Pair
                                (HOL.cv.Pair (HOL.cv.Num 0)
                                  (HOL.cv.Pair (HOL.cv.Num 35)
                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                            (HOL.cv.Pair (HOL.cv.Num 102)
                                              (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))
                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))
                                  (HOL.cv.Pair
                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                      (HOL.cv.Pair (HOL.cv.Num 35)
                                        (HOL.cv.Pair (HOL.cv.Num 105)
                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                              (HOL.cv.Pair (HOL.cv.Num 100)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                                            (HOL.cv.Pair (HOL.cv.Num 40)
                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                                  (HOL.cv.Pair (HOL.cv.Num 65)
                                                                    (HOL.cv.Pair (HOL.cv.Num 80)
                                                                      (HOL.cv.Pair (HOL.cv.Num 80)
                                                                        (HOL.cv.Pair (HOL.cv.Num 76)
                                                                          (HOL.cv.Pair (HOL.cv.Num 69)
                                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                    (HOL.cv.Num
                                                                                      0)))))))))))))))))))))))))
                                    (HOL.cv.Pair
                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                        (HOL.cv.Pair (HOL.cv.Num 35)
                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 102)
                                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                          (HOL.cv.Pair (HOL.cv.Num 119)
                                                            (HOL.cv.Pair (HOL.cv.Num 99)
                                                              (HOL.cv.Pair (HOL.cv.Num 109)
                                                                (HOL.cv.Pair (HOL.cv.Num 108)
                                                                  (HOL.cv.Pair (HOL.cv.Num 40)
                                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                                      (HOL.cv.Pair (HOL.cv.Num 41)
                                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                              (HOL.cv.Num 0)))))))))))))))))))))
                                      (HOL.cv.Pair
                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                          (HOL.cv.Pair (HOL.cv.Num 35)
                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                              (HOL.cv.Pair (HOL.cv.Num 108)
                                                (HOL.cv.Pair (HOL.cv.Num 105)
                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                    (HOL.cv.Pair (HOL.cv.Num 32)
                                                      (HOL.cv.Pair (HOL.cv.Num 100)
                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                                            (HOL.cv.Pair (HOL.cv.Num 105)
                                                              (HOL.cv.Pair (HOL.cv.Num 110)
                                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                                                    (HOL.cv.Pair (HOL.cv.Num 40)
                                                                      (HOL.cv.Pair (HOL.cv.Num 95)
                                                                        (HOL.cv.Pair (HOL.cv.Num 95)
                                                                          (HOL.cv.Pair (HOL.cv.Num 87)
                                                                            (HOL.cv.Pair (HOL.cv.Num 73)
                                                                              (HOL.cv.Pair (HOL.cv.Num 78)
                                                                                (HOL.cv.Pair (HOL.cv.Num 51)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 50)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                        (HOL.cv.Num
                                                                                          0)))))))))))))))))))))))))
                                        (HOL.cv.Pair
                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                            (HOL.cv.Pair (HOL.cv.Num 35)
                                              (HOL.cv.Pair (HOL.cv.Num 32)
                                                (HOL.cv.Pair (HOL.cv.Num 100)
                                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                                    (HOL.cv.Pair (HOL.cv.Num 102)
                                                      (HOL.cv.Pair (HOL.cv.Num 105)
                                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                              (HOL.cv.Pair (HOL.cv.Num 119)
                                                                (HOL.cv.Pair (HOL.cv.Num 99)
                                                                  (HOL.cv.Pair (HOL.cv.Num 109)
                                                                    (HOL.cv.Pair (HOL.cv.Num 108)
                                                                      (HOL.cv.Pair (HOL.cv.Num 40)
                                                                        (HOL.cv.Pair (HOL.cv.Num 115)
                                                                          (HOL.cv.Pair (HOL.cv.Num 41)
                                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                                              (HOL.cv.Pair (HOL.cv.Num 119)
                                                                                (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 111)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 119)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 35)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 35)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 115)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 10)
                                                                                                      (HOL.cv.Num
                                                                                                        0)))))))))))))))))))))))))))))))
                                          (HOL.cv.Pair
                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                              (HOL.cv.Pair (HOL.cv.Num 35)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 108)
                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                        (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))
                                            (HOL.cv.Pair
                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                (HOL.cv.Pair (HOL.cv.Num 35)
                                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                        (HOL.cv.Pair (HOL.cv.Num 102)
                                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                                            (HOL.cv.Pair (HOL.cv.Num 110)
                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                  (HOL.cv.Pair (HOL.cv.Num 119)
                                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                                      (HOL.cv.Pair (HOL.cv.Num 109)
                                                                        (HOL.cv.Pair (HOL.cv.Num 108)
                                                                          (HOL.cv.Pair (HOL.cv.Num 40)
                                                                            (HOL.cv.Pair (HOL.cv.Num 115)
                                                                              (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                      (HOL.cv.Num 0)))))))))))))))))))))
                                              (HOL.cv.Pair
                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                  (HOL.cv.Pair (HOL.cv.Num 35)
                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                                            (HOL.cv.Pair (HOL.cv.Num 102)
                                                              (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))
                                                (HOL.cv.Pair
                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                    (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))
                                                  (HOL.cv.Pair
                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                      (HOL.cv.Pair (HOL.cv.Num 35)
                                                        (HOL.cv.Pair (HOL.cv.Num 105)
                                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                              (HOL.cv.Pair (HOL.cv.Num 100)
                                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                                                            (HOL.cv.Pair (HOL.cv.Num 40)
                                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 65)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 80)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 80)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 76)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 69)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 95)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 41)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 10)
                                                                                                    (HOL.cv.Num
                                                                                                      0)))))))))))))))))))))))))
                                                    (HOL.cv.Pair
                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                        (HOL.cv.Pair (HOL.cv.Num 46)
                                                          (HOL.cv.Pair (HOL.cv.Num 109)
                                                            (HOL.cv.Pair (HOL.cv.Num 97)
                                                              (HOL.cv.Pair (HOL.cv.Num 99)
                                                                (HOL.cv.Pair (HOL.cv.Num 114)
                                                                  (HOL.cv.Pair (HOL.cv.Num 111)
                                                                    (HOL.cv.Pair (HOL.cv.Num 32)
                                                                      (HOL.cv.Pair (HOL.cv.Num 95)
                                                                        (HOL.cv.Pair (HOL.cv.Num 109)
                                                                          (HOL.cv.Pair (HOL.cv.Num 97)
                                                                            (HOL.cv.Pair (HOL.cv.Num 107)
                                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 121)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 109)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 101)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 44)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 32)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 98)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 97)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            115)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              101)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                44)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  32)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    108)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      101)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        110)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          10)
                                                                                                                        (HOL.cv.Num
                                                                                                                          0))))))))))))))))))))))))))))))))))
                                                      (HOL.cv.Pair
                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                          (HOL.cv.Pair (HOL.cv.Num 46)
                                                            (HOL.cv.Pair (HOL.cv.Num 115)
                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                (HOL.cv.Pair (HOL.cv.Num 116)
                                                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                                                    (HOL.cv.Pair (HOL.cv.Num 92)
                                                                      (HOL.cv.Pair (HOL.cv.Num 110)
                                                                        (HOL.cv.Pair (HOL.cv.Num 97)
                                                                          (HOL.cv.Pair (HOL.cv.Num 109)
                                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                                              (HOL.cv.Pair (HOL.cv.Num 44)
                                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 99)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 107)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 109)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 97)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 105)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 110)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 43)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 92)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            98)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              97)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                115)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  101)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    10)
                                                                                                                  (HOL.cv.Num
                                                                                                                    0))))))))))))))))))))))))))))))
                                                        (HOL.cv.Pair
                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                            (HOL.cv.Pair (HOL.cv.Num 46)
                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                (HOL.cv.Pair (HOL.cv.Num 110)
                                                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                                                      (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))
                                                          (HOL.cv.Pair
                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                              (HOL.cv.Pair (HOL.cv.Num 35)
                                                                (HOL.cv.Pair (HOL.cv.Num 32)
                                                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                                      (HOL.cv.Pair (HOL.cv.Num 102)
                                                                        (HOL.cv.Pair (HOL.cv.Num 105)
                                                                          (HOL.cv.Pair (HOL.cv.Num 110)
                                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                                              (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 107)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 121)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 109)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 40)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 110)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 97)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 109)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 101)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            44)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              98)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                97)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  115)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    101)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      44)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        108)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          101)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            110)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              41)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                32)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  95)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    109)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      97)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        107)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          101)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            115)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              121)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                109)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  32)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    110)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      97)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        109)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          101)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            44)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              32)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                98)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  97)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    115)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      101)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        44)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          32)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            108)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              101)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                110)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  10)
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                            (HOL.cv.Pair
                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                (HOL.cv.Pair (HOL.cv.Num 35)
                                                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                                                    (HOL.cv.Pair (HOL.cv.Num 108)
                                                                      (HOL.cv.Pair (HOL.cv.Num 105)
                                                                        (HOL.cv.Pair (HOL.cv.Num 102)
                                                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                (HOL.cv.Pair (HOL.cv.Num 102)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 40)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 95)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 87)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 73)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 78)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 51)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            50)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              41)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                10)
                                                                                                              (HOL.cv.Num
                                                                                                                0)))))))))))))))))))))))))
                                                              (HOL.cv.Pair
                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                  (HOL.cv.Pair (HOL.cv.Num 46)
                                                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                                                        (HOL.cv.Pair (HOL.cv.Num 99)
                                                                          (HOL.cv.Pair (HOL.cv.Num 114)
                                                                            (HOL.cv.Pair (HOL.cv.Num 111)
                                                                              (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 107)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 121)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 109)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 32)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 110)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 97)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 109)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            101)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              44)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  98)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    97)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      115)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        101)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          44)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            32)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              108)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                101)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  110)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    10)
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    0))))))))))))))))))))))))))))))))))
                                                                (HOL.cv.Pair
                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                    (HOL.cv.Pair (HOL.cv.Num 46)
                                                                      (HOL.cv.Pair (HOL.cv.Num 115)
                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                          (HOL.cv.Pair (HOL.cv.Num 116)
                                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                                              (HOL.cv.Pair (HOL.cv.Num 92)
                                                                                (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 44)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 99)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 97)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 107)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 101)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 95)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 109)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            97)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              105)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                110)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  43)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    92)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      98)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        97)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          115)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            101)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              10)
                                                                                                                            (HOL.cv.Num
                                                                                                                              0))))))))))))))))))))))))))))))
                                                                  (HOL.cv.Pair
                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                      (HOL.cv.Pair (HOL.cv.Num 46)
                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                          (HOL.cv.Pair (HOL.cv.Num 110)
                                                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                                                              (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                  (HOL.cv.Num 0))))))))
                                                                    (HOL.cv.Pair
                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                        (HOL.cv.Pair (HOL.cv.Num 35)
                                                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                (HOL.cv.Pair (HOL.cv.Num 102)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 107)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 101)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 115)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 121)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 109)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            40)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              110)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                97)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  109)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    101)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      44)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        98)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          97)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            115)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              101)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                44)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  108)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    101)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      110)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        41)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          32)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            95)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              109)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                97)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  107)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    101)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      115)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        121)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          109)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            32)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              110)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                97)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  109)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    101)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      44)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        32)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          98)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            97)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              115)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                101)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  44)
                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                    32)
                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                      108)
                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                        101)
                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                          110)
                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            10)
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                                          (HOL.cv.Pair (HOL.cv.Num 35)
                                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                                              (HOL.cv.Pair (HOL.cv.Num 108)
                                                                                (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                      (HOL.cv.Num 0))))))))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                            (HOL.cv.Pair (HOL.cv.Num 46)
                                                                              (HOL.cv.Pair (HOL.cv.Num 109)
                                                                                (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 99)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 114)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 111)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 109)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 97)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 107)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 101)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 115)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 121)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            109)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              32)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                110)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  97)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    109)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      101)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        44)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          32)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            98)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              97)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                115)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  101)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    44)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      32)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        108)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          101)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            110)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              10)
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              0))))))))))))))))))))))))))))))))))
                                                                          (HOL.cv.Pair
                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                              (HOL.cv.Pair (HOL.cv.Num 46)
                                                                                (HOL.cv.Pair (HOL.cv.Num 108)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 111)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 108)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 92)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 110)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 97)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 109)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 101)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 10)
                                                                                                        (HOL.cv.Num
                                                                                                          0)))))))))))))))
                                                                            (HOL.cv.Pair
                                                                              (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                (HOL.cv.Pair (HOL.cv.Num 46)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 116)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 92)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 110)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 97)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 109)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 101)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 44)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 32)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            99)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              97)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                107)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  101)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    95)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      109)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        97)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          105)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            110)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              43)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                92)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  98)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    97)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      115)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        101)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          10)
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          0))))))))))))))))))))))))))))))
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 46)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 122)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 92)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 110)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 97)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 109)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 101)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            44)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              32)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                92)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  108)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    101)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      110)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        10)
                                                                                                                      (HOL.cv.Num
                                                                                                                        0))))))))))))))))))))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 46)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 116)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 121)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 112)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 101)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 32)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 92)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 110)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 97)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 109)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            101)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              44)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  102)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    117)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      110)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        99)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          116)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            105)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              111)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                110)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  10)
                                                                                                                                (HOL.cv.Num
                                                                                                                                  0))))))))))))))))))))))))
                                                                                  (HOL.cv.Pair
                                                                                    (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 46)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 100)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 109)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 10)
                                                                                                  (HOL.cv.Num 0))))))))
                                                                                    (HOL.cv.Pair
                                                                                      (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 35)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 100)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 101)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 102)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 105)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 110)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 101)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            32)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              109)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                97)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  107)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    101)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      115)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        121)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          109)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            40)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              110)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                97)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  109)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    101)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      44)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        98)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          97)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            115)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              101)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                44)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  108)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    101)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      110)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        41)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          32)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            95)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              109)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                97)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  107)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    101)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      115)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        121)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          109)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            32)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              110)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                97)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  109)
                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                    101)
                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                      44)
                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                        32)
                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                          98)
                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            97)
                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                              115)
                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                101)
                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                  44)
                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                    32)
                                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                                      108)
                                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                                        101)
                                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                                          110)
                                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                            10)
                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                            0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 35)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 101)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 110)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 100)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 105)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 102)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 10)
                                                                                                        (HOL.cv.Num
                                                                                                          0)))))))))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                              (HOL.cv.Num 0)))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 0)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 35)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 100)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 101)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 102)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 105)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            110)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              101)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  68)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    65)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      84)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        65)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          95)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            66)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              85)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                70)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  70)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    69)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      82)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        95)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          83)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            73)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              90)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                69)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  32)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    49)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      54)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        55)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          55)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            55)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              50)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                49)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  54)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    10)
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    0))))))))))))))))))))))))))))))))))))
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 0)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 35)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 100)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 101)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 102)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            105)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              110)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                101)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  32)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    67)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      79)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        68)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          69)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            95)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              66)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                85)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  70)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    70)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      69)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        82)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          95)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            83)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              73)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                90)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  69)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    32)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      32)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        53)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          50)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            52)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              50)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                56)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  56)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    48)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      10)
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      0))))))))))))))))))))))))))))))))))))
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 0)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 10)
                                                                                                    (HOL.cv.Num 0)))
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 0)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 32)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 32)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            32)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              32)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  46)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    102)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      105)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        108)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          101)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            32)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              32)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                32)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  32)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    32)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      32)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        32)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          32)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            34)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              99)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                97)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  107)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    101)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      46)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        83)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          34)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            10)
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            0)))))))))))))))))))))))))))))
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 0)
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 10)
                                                                                                        (HOL.cv.Num 0)))
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Num 0)
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num
                                                                                                            47)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              42)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  84)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    104)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      101)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        32)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          103)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            101)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              110)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                101)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  114)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    97)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      116)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        101)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          100)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            32)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              99)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                111)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  100)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    101)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      32)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        100)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          111)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            101)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              115)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                32)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  110)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    111)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      116)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        32)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          110)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            101)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              101)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                100)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  32)
                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                    97)
                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                      110)
                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                        32)
                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                          101)
                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            120)
                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                              101)
                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                99)
                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                  117)
                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                    116)
                                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                                      97)
                                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                                        98)
                                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                                          108)
                                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                            101)
                                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                                              32)
                                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                                115)
                                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                                  116)
                                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                                    97)
                                                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                                                      99)
                                                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                                                        107)
                                                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                                                          32)
                                                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                                                            42)
                                                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                                                              47)
                                                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                                                10)
                                                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                                                0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
                                                                                                      (HOL.cv.Pair
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Num 0)
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              35)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                105)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  102)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    32)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      100)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        101)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          102)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            105)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              110)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                101)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  100)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    40)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      95)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        95)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          69)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            76)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              70)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                95)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  95)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    41)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      10)
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      0)))))))))))))))))))))))
                                                                                                        (HOL.cv.Pair
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Num
                                                                                                              0)
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                32)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  32)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    32)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      32)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        32)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          46)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            115)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              101)
                                                                                                                            (HOL.cv.Pair
                                                                                                                              (HOL.cv.Num
                                                                                                                                99)
                                                                                                                              (HOL.cv.Pair
                                                                                                                                (HOL.cv.Num
                                                                                                                                  116)
                                                                                                                                (HOL.cv.Pair
                                                                                                                                  (HOL.cv.Num
                                                                                                                                    105)
                                                                                                                                  (HOL.cv.Pair
                                                                                                                                    (HOL.cv.Num
                                                                                                                                      111)
                                                                                                                                    (HOL.cv.Pair
                                                                                                                                      (HOL.cv.Num
                                                                                                                                        110)
                                                                                                                                      (HOL.cv.Pair
                                                                                                                                        (HOL.cv.Num
                                                                                                                                          32)
                                                                                                                                        (HOL.cv.Pair
                                                                                                                                          (HOL.cv.Num
                                                                                                                                            46)
                                                                                                                                          (HOL.cv.Pair
                                                                                                                                            (HOL.cv.Num
                                                                                                                                              110)
                                                                                                                                            (HOL.cv.Pair
                                                                                                                                              (HOL.cv.Num
                                                                                                                                                111)
                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                (HOL.cv.Num
                                                                                                                                                  116)
                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                    101)
                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                      46)
                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                        71)
                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                          78)
                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                            85)
                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                              45)
                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                115)
                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                  116)
                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                    97)
                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                      99)
                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                        107)
                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                          44)
                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                            34)
                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                              34)
                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                44)
                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                  37)
                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                    112)
                                                                                                                                                                                  (HOL.cv.Pair
                                                                                                                                                                                    (HOL.cv.Num
                                                                                                                                                                                      114)
                                                                                                                                                                                    (HOL.cv.Pair
                                                                                                                                                                                      (HOL.cv.Num
                                                                                                                                                                                        111)
                                                                                                                                                                                      (HOL.cv.Pair
                                                                                                                                                                                        (HOL.cv.Num
                                                                                                                                                                                          103)
                                                                                                                                                                                        (HOL.cv.Pair
                                                                                                                                                                                          (HOL.cv.Num
                                                                                                                                                                                            98)
                                                                                                                                                                                          (HOL.cv.Pair
                                                                                                                                                                                            (HOL.cv.Num
                                                                                                                                                                                              105)
                                                                                                                                                                                            (HOL.cv.Pair
                                                                                                                                                                                              (HOL.cv.Num
                                                                                                                                                                                                116)
                                                                                                                                                                                              (HOL.cv.Pair
                                                                                                                                                                                                (HOL.cv.Num
                                                                                                                                                                                                  115)
                                                                                                                                                                                                (HOL.cv.Pair
                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                    10)
                                                                                                                                                                                                  (HOL.cv.Num
                                                                                                                                                                                                    0)))))))))))))))))))))))))))))))))))))))))))))
                                                                                                          (HOL.cv.Pair
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Num
                                                                                                                0)
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  35)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    101)
                                                                                                                  (HOL.cv.Pair
                                                                                                                    (HOL.cv.Num
                                                                                                                      110)
                                                                                                                    (HOL.cv.Pair
                                                                                                                      (HOL.cv.Num
                                                                                                                        100)
                                                                                                                      (HOL.cv.Pair
                                                                                                                        (HOL.cv.Num
                                                                                                                          105)
                                                                                                                        (HOL.cv.Pair
                                                                                                                          (HOL.cv.Num
                                                                                                                            102)
                                                                                                                          (HOL.cv.Pair
                                                                                                                            (HOL.cv.Num
                                                                                                                              10)
                                                                                                                            (HOL.cv.Num
                                                                                                                              0)))))))))
                                                                                                            (HOL.cv.Pair
                                                                                                              (HOL.cv.Pair
                                                                                                                (HOL.cv.Num
                                                                                                                  0)
                                                                                                                (HOL.cv.Pair
                                                                                                                  (HOL.cv.Num
                                                                                                                    10)
                                                                                                                  (HOL.cv.Num
                                                                                                                    0)))
                                                                                                              (HOL.cv.Num
                                                                                                                0))))))))))))))))))))))))))))))))))))))))))))))))))))))

end backend_cv
