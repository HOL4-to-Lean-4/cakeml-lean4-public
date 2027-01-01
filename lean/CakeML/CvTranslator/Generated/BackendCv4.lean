import CakeML.CvTranslator.Generated.BackendCv3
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


/- HOL4: ∀cv_ch.
    cv_export_escape_sym_char cv_ch =
    (let
       cv0 = cv_ch
     in
       cv_if
         (cv_if
            (cv_if (cv_sub (cv$Num 1) (cv_lt cv0 (cv$Num 97))) (cv_sub (cv$Num 1) (cv_lt (cv$Num 122) cv0)) (cv$Num 0))
            (cv$Num 1)
            (cv_if
               (cv_if (cv_sub (cv$Num 1) (cv_lt cv0 (cv$Num 65))) (cv_sub (cv$Num 1) (cv_lt (cv$Num 90) cv0)) (cv$Num 0))
               (cv$Num 1)
               (cv_if
                  (cv_if (cv_sub (cv$Num 1) (cv_lt cv0 (cv$Num 48))) (cv_sub (cv$Num 1) (cv_lt (cv$Num 57) cv0))
                     (cv$Num 0)) (cv$Num 1) (cv_eq cv0 (cv$Num 95))))) (cv_mlstring_chr_to_str cv_ch)
         (cv_mlstring_strcat
            (cv_mlstring_strcat (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 36) (cv$Num 0))) (cv_mlint_num_to_str cv0))
            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Num 0))))) -/
def cv_export_escape_sym_char (cv_ch : cv) : cv :=
  let cv0 := cv_ch;
  cv_if
    (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt cv0 (cv.Num 97))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 122) cv0)) (cv.Num 0))
      (cv.Num 1)
      (cv_if (cv_if (cv_sub (cv.Num 1) (cv_lt cv0 (cv.Num 65))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 90) cv0)) (cv.Num 0))
        (cv.Num 1)
        (cv_if
          (cv_if (cv_sub (cv.Num 1) (cv_lt cv0 (cv.Num 48))) (cv_sub (cv.Num 1) (cv_lt (cv.Num 57) cv0)) (cv.Num 0))
          (cv.Num 1) (cv_eq cv0 (cv.Num 95)))))
    (cv_mlstring_chr_to_str cv_ch)
    (cv_mlstring_strcat
      (cv_mlstring_strcat (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 36) (cv.Num 0))) (cv_mlint_num_to_str cv0))
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 95) (cv.Num 0))))

/- HOL4: ∀cv_lsyms. cv_export_emit_symbols cv_lsyms = cv_FOLDL_emit_symbol_Nil cv_lsyms (cv$Num 2) -/
def cv_export_emit_symbols (cv_lsyms : cv) : cv := cv_FOLDL_emit_symbol_Nil cv_lsyms (cv.Num 2)

/- HOL4: ∀cv_word_directive cv_ret.
    cv_export_data_section cv_word_directive cv_ret =
    cv_MAP_lam_implode_APPEND_CONS_CH
      (cv_APPEND
         (cv_APPEND
            (cv$Pair
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 46)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 97) (cv$Num 0)))))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 46)
                                    (cv$Pair (cv$Num 112)
                                       (cv$Pair (cv$Num 50)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 103)
                                                      (cv$Pair (cv$Num 110)
                                                         (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 51) (cv$Num 0))))))))))))))))
                  (cv$Pair
                     (cv_APPEND
                        (cv_APPEND
                           (cv$Pair (cv$Num 99)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 99)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 40)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 109)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 95)
                                                         (cv$Pair (cv$Num 104)
                                                            (cv$Pair (cv$Num 101)
                                                               (cv$Pair (cv$Num 97)
                                                                  (cv$Pair (cv$Num 112)
                                                                     (cv$Pair (cv$Num 41)
                                                                        (cv$Pair (cv$Num 58)
                                                                           (cv$Pair (cv$Num 32) (cv$Num 0))))))))))))))))))
                           cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0))))
                     (cv$Pair
                        (cv_APPEND
                           (cv_APPEND
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 40)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 109)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 95)
                                                            (cv$Pair (cv$Num 115)
                                                               (cv$Pair (cv$Num 116)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 99)
                                                                        (cv$Pair (cv$Num 107)
                                                                           (cv$Pair (cv$Num 41)
                                                                              (cv$Pair (cv$Num 58)
                                                                                 (cv$Pair (cv$Num 32) (cv$Num 0)))))))))))))))))))
                              cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0))))
                        (cv$Pair
                           (cv_APPEND
                              (cv_APPEND
                                 (cv$Pair (cv$Num 99)
                                    (cv$Pair (cv$Num 100)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 99)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 40)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 109)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 116)
                                                                     (cv$Pair (cv$Num 97)
                                                                        (cv$Pair (cv$Num 99)
                                                                           (cv$Pair (cv$Num 107)
                                                                              (cv$Pair (cv$Num 101)
                                                                                 (cv$Pair (cv$Num 110)
                                                                                    (cv$Pair (cv$Num 100)
                                                                                       (cv$Pair (cv$Num 41)
                                                                                          (cv$Pair (cv$Num 58)
                                                                                             (cv$Pair (cv$Num 32)
                                                                                                (cv$Num 0))))))))))))))))))))))
                                 cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0)))) (cv$Num 0))))))
            (cv_if cv_ret
               (cv$Pair
                  (cv_APPEND
                     (cv_APPEND
                        (cv$Pair (cv$Num 114)
                           (cv$Pair (cv$Num 101)
                              (cv$Pair (cv$Num 116)
                                 (cv$Pair (cv$Num 95)
                                    (cv$Pair (cv$Num 98)
                                       (cv$Pair (cv$Num 97)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 32) (cv$Num 0)))))))))))
                        cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0))))
                  (cv$Pair
                     (cv_APPEND
                        (cv_APPEND
                           (cv$Pair (cv$Num 114)
                              (cv$Pair (cv$Num 101)
                                 (cv$Pair (cv$Num 116)
                                    (cv$Pair (cv$Num 95)
                                       (cv$Pair (cv$Num 115)
                                          (cv$Pair (cv$Num 116)
                                             (cv$Pair (cv$Num 97)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 32) (cv$Num 0))))))))))))
                           cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0))))
                     (cv$Pair
                        (cv_APPEND
                           (cv_APPEND
                              (cv$Pair (cv$Num 114)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 95)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 116)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 99)
                                                      (cv$Pair (cv$Num 107)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 100)
                                                                  (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 32) (cv$Num 0)))))))))))))))
                              cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0))))
                        (cv$Pair
                           (cv_APPEND
                              (cv_APPEND
                                 (cv$Pair (cv$Num 99)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 110)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 101)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 114)
                                                            (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 32) (cv$Num 0))))))))))))
                                 cv_word_directive) (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 48) (cv$Num 0)))) (cv$Num 0)))))
               (cv$Num 0)))
         (cv$Pair
            (cv$Pair (cv$Num 32)
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 46)
                              (cv$Pair (cv$Num 112)
                                 (cv$Pair (cv$Num 50)
                                    (cv$Pair (cv$Num 97)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 105)
                                             (cv$Pair (cv$Num 103)
                                                (cv$Pair (cv$Num 110)
                                                   (cv$Pair (cv$Num 32) (cv$Pair (cv$Num 51) (cv$Num 0))))))))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 99)
                  (cv$Pair (cv$Num 97)
                     (cv$Pair (cv$Num 107)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 95)
                              (cv$Pair (cv$Num 98)
                                 (cv$Pair (cv$Num 105)
                                    (cv$Pair (cv$Num 116)
                                       (cv$Pair (cv$Num 109)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 112)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 58) (cv$Num 0))))))))))))))
               (cv$Num 0)))) -/
def cv_export_data_section (cv_word_directive : cv) (cv_ret : cv) : cv :=
  cv_MAP_lam_implode_APPEND_CONS_CH
    (cv_APPEND
      (cv_APPEND
        (cv.Pair
          (cv.Pair (cv.Num 32)
            (cv.Pair (cv.Num 32)
              (cv.Pair (cv.Num 32)
                (cv.Pair (cv.Num 32)
                  (cv.Pair (cv.Num 32)
                    (cv.Pair (cv.Num 46)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Num 0)))))))))))
          (cv.Pair
            (cv.Pair (cv.Num 32)
              (cv.Pair (cv.Num 32)
                (cv.Pair (cv.Num 32)
                  (cv.Pair (cv.Num 32)
                    (cv.Pair (cv.Num 32)
                      (cv.Pair (cv.Num 46)
                        (cv.Pair (cv.Num 112)
                          (cv.Pair (cv.Num 50)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 105)
                                  (cv.Pair (cv.Num 103)
                                    (cv.Pair (cv.Num 110)
                                      (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 51) (cv.Num 0))))))))))))))))
            (cv.Pair
              (cv_APPEND
                (cv_APPEND
                  (cv.Pair (cv.Num 99)
                    (cv.Pair (cv.Num 100)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 99)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 40)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 109)
                                  (cv.Pair (cv.Num 108)
                                    (cv.Pair (cv.Num 95)
                                      (cv.Pair (cv.Num 104)
                                        (cv.Pair (cv.Num 101)
                                          (cv.Pair (cv.Num 97)
                                            (cv.Pair (cv.Num 112)
                                              (cv.Pair (cv.Num 41)
                                                (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))))))))
                  cv_word_directive)
                (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
              (cv.Pair
                (cv_APPEND
                  (cv_APPEND
                    (cv.Pair (cv.Num 99)
                      (cv.Pair (cv.Num 100)
                        (cv.Pair (cv.Num 101)
                          (cv.Pair (cv.Num 99)
                            (cv.Pair (cv.Num 108)
                              (cv.Pair (cv.Num 40)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 109)
                                    (cv.Pair (cv.Num 108)
                                      (cv.Pair (cv.Num 95)
                                        (cv.Pair (cv.Num 115)
                                          (cv.Pair (cv.Num 116)
                                            (cv.Pair (cv.Num 97)
                                              (cv.Pair (cv.Num 99)
                                                (cv.Pair (cv.Num 107)
                                                  (cv.Pair (cv.Num 41)
                                                    (cv.Pair (cv.Num 58)
                                                      (cv.Pair (cv.Num 32) (cv.Num 0)))))))))))))))))))
                    cv_word_directive)
                  (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
                (cv.Pair
                  (cv_APPEND
                    (cv_APPEND
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 100)
                          (cv.Pair (cv.Num 101)
                            (cv.Pair (cv.Num 99)
                              (cv.Pair (cv.Num 108)
                                (cv.Pair (cv.Num 40)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 109)
                                      (cv.Pair (cv.Num 108)
                                        (cv.Pair (cv.Num 95)
                                          (cv.Pair (cv.Num 115)
                                            (cv.Pair (cv.Num 116)
                                              (cv.Pair (cv.Num 97)
                                                (cv.Pair (cv.Num 99)
                                                  (cv.Pair (cv.Num 107)
                                                    (cv.Pair (cv.Num 101)
                                                      (cv.Pair (cv.Num 110)
                                                        (cv.Pair (cv.Num 100)
                                                          (cv.Pair (cv.Num 41)
                                                            (cv.Pair (cv.Num 58)
                                                              (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))))))))))))
                      cv_word_directive)
                    (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
                  (cv.Num 0))))))
        (cv_if cv_ret
          (cv.Pair
            (cv_APPEND
              (cv_APPEND
                (cv.Pair (cv.Num 114)
                  (cv.Pair (cv.Num 101)
                    (cv.Pair (cv.Num 116)
                      (cv.Pair (cv.Num 95)
                        (cv.Pair (cv.Num 98)
                          (cv.Pair (cv.Num 97)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 32) (cv.Num 0)))))))))))
                cv_word_directive)
              (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
            (cv.Pair
              (cv_APPEND
                (cv_APPEND
                  (cv.Pair (cv.Num 114)
                    (cv.Pair (cv.Num 101)
                      (cv.Pair (cv.Num 116)
                        (cv.Pair (cv.Num 95)
                          (cv.Pair (cv.Num 115)
                            (cv.Pair (cv.Num 116)
                              (cv.Pair (cv.Num 97)
                                (cv.Pair (cv.Num 99)
                                  (cv.Pair (cv.Num 107) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))
                  cv_word_directive)
                (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
              (cv.Pair
                (cv_APPEND
                  (cv_APPEND
                    (cv.Pair (cv.Num 114)
                      (cv.Pair (cv.Num 101)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 95)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 116)
                                (cv.Pair (cv.Num 97)
                                  (cv.Pair (cv.Num 99)
                                    (cv.Pair (cv.Num 107)
                                      (cv.Pair (cv.Num 101)
                                        (cv.Pair (cv.Num 110)
                                          (cv.Pair (cv.Num 100)
                                            (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 32) (cv.Num 0)))))))))))))))
                    cv_word_directive)
                  (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
                (cv.Pair
                  (cv_APPEND
                    (cv_APPEND
                      (cv.Pair (cv.Num 99)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 110)
                            (cv.Pair (cv.Num 95)
                              (cv.Pair (cv.Num 101)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 116)
                                    (cv.Pair (cv.Num 101)
                                      (cv.Pair (cv.Num 114)
                                        (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 32) (cv.Num 0))))))))))))
                      cv_word_directive)
                    (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 48) (cv.Num 0))))
                  (cv.Num 0)))))
          (cv.Num 0)))
      (cv.Pair
        (cv.Pair (cv.Num 32)
          (cv.Pair (cv.Num 32)
            (cv.Pair (cv.Num 32)
              (cv.Pair (cv.Num 32)
                (cv.Pair (cv.Num 32)
                  (cv.Pair (cv.Num 46)
                    (cv.Pair (cv.Num 112)
                      (cv.Pair (cv.Num 50)
                        (cv.Pair (cv.Num 97)
                          (cv.Pair (cv.Num 108)
                            (cv.Pair (cv.Num 105)
                              (cv.Pair (cv.Num 103)
                                (cv.Pair (cv.Num 110)
                                  (cv.Pair (cv.Num 32) (cv.Pair (cv.Num 51) (cv.Num 0))))))))))))))))
        (cv.Pair
          (cv.Pair (cv.Num 99)
            (cv.Pair (cv.Num 97)
              (cv.Pair (cv.Num 107)
                (cv.Pair (cv.Num 101)
                  (cv.Pair (cv.Num 95)
                    (cv.Pair (cv.Num 98)
                      (cv.Pair (cv.Num 105)
                        (cv.Pair (cv.Num 116)
                          (cv.Pair (cv.Num 109)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 58) (cv.Num 0))))))))))))))
          (cv.Num 0))))

/- HOL4: ∀cv.
    cv_export_data_buffer cv =
    cv$Pair
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 32)
            (cv$Pair (cv$Num 32)
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 46)
                           (cv$Pair (cv$Num 103)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 98)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 32)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 99)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 40)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 107)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 95)
                                                                              (cv$Pair (cv$Num 98)
                                                                                 (cv$Pair (cv$Num 105)
                                                                                    (cv$Pair (cv$Num 116)
                                                                                       (cv$Pair (cv$Num 109)
                                                                                          (cv$Pair (cv$Num 97)
                                                                                             (cv$Pair (cv$Num 112)
                                                                                                (cv$Pair (cv$Num 115)
                                                                                                   (cv$Pair (cv$Num 95)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 98)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 117)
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
                                                                                                                              95)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 98)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    101)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       103)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          105)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             110)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                41)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   10)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))))))))))))))))))))))))))))))))))))))))))))
      (cv$Pair
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 99)
               (cv$Pair (cv$Num 100)
                  (cv$Pair (cv$Num 101)
                     (cv$Pair (cv$Num 99)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 40)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 107)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 98)
                                                (cv$Pair (cv$Num 105)
                                                   (cv$Pair (cv$Num 116)
                                                      (cv$Pair (cv$Num 109)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 112)
                                                               (cv$Pair (cv$Num 115)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 98)
                                                                        (cv$Pair (cv$Num 117)
                                                                           (cv$Pair (cv$Num 102)
                                                                              (cv$Pair (cv$Num 102)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 114)
                                                                                       (cv$Pair (cv$Num 95)
                                                                                          (cv$Pair (cv$Num 98)
                                                                                             (cv$Pair (cv$Num 101)
                                                                                                (cv$Pair (cv$Num 103)
                                                                                                   (cv$Pair (cv$Num 105)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 110)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 41)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  58)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     10)
                                                                                                                  (cv$Num
                                                                                                                     0))))))))))))))))))))))))))))))))))))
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
                                                   (cv$Pair (cv$Num 69)
                                                      (cv$Pair (cv$Num 86)
                                                         (cv$Pair (cv$Num 65)
                                                            (cv$Pair (cv$Num 76)
                                                               (cv$Pair (cv$Num 41) (cv$Pair (cv$Num 10) (cv$Num 0))))))))))))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 46)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 32)
                                                      (cv$Pair (cv$Num 68)
                                                         (cv$Pair (cv$Num 65)
                                                            (cv$Pair (cv$Num 84)
                                                               (cv$Pair (cv$Num 65)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 66)
                                                                        (cv$Pair (cv$Num 85)
                                                                           (cv$Pair (cv$Num 70)
                                                                              (cv$Pair (cv$Num 70)
                                                                                 (cv$Pair (cv$Num 69)
                                                                                    (cv$Pair (cv$Num 82)
                                                                                       (cv$Pair (cv$Num 95)
                                                                                          (cv$Pair (cv$Num 83)
                                                                                             (cv$Pair (cv$Num 73)
                                                                                                (cv$Pair (cv$Num 90)
                                                                                                   (cv$Pair (cv$Num 69)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 10)
                                                                                                         (cv$Num 0)))))))))))))))))))))))))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 35)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 10) (cv$Num 0)))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 32)
                                       (cv$Pair (cv$Num 46)
                                          (cv$Pair (cv$Num 103)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 98)
                                                      (cv$Pair (cv$Num 108)
                                                         (cv$Pair (cv$Num 32)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 100)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 99)
                                                                        (cv$Pair (cv$Num 108)
                                                                           (cv$Pair (cv$Num 40)
                                                                              (cv$Pair (cv$Num 99)
                                                                                 (cv$Pair (cv$Num 97)
                                                                                    (cv$Pair (cv$Num 107)
                                                                                       (cv$Pair (cv$Num 101)
                                                                                          (cv$Pair (cv$Num 95)
                                                                                             (cv$Pair (cv$Num 98)
                                                                                                (cv$Pair (cv$Num 105)
                                                                                                   (cv$Pair (cv$Num 116)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 109)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 97)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  112)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     115)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        95)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           98)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              117)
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
                                                                                                                                             95)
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
                                                                                                                                                         41)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            10)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))))))))))))))))))))))))))))))))))))))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 99)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 101)
                                    (cv$Pair (cv$Num 99)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 40)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 107)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 95)
                                                            (cv$Pair (cv$Num 98)
                                                               (cv$Pair (cv$Num 105)
                                                                  (cv$Pair (cv$Num 116)
                                                                     (cv$Pair (cv$Num 109)
                                                                        (cv$Pair (cv$Num 97)
                                                                           (cv$Pair (cv$Num 112)
                                                                              (cv$Pair (cv$Num 115)
                                                                                 (cv$Pair (cv$Num 95)
                                                                                    (cv$Pair (cv$Num 98)
                                                                                       (cv$Pair (cv$Num 117)
                                                                                          (cv$Pair (cv$Num 102)
                                                                                             (cv$Pair (cv$Num 102)
                                                                                                (cv$Pair (cv$Num 101)
                                                                                                   (cv$Pair (cv$Num 114)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 95)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 101)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  110)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     100)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        41)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           58)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Num
                                                                                                                              0))))))))))))))))))))))))))))))))))
                        (cv$Num 0))))))) -/
def cv_export_data_buffer (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair
    (HOL.cv.Pair (HOL.cv.Num 0)
      (HOL.cv.Pair (HOL.cv.Num 32)
        (HOL.cv.Pair (HOL.cv.Num 32)
          (HOL.cv.Pair (HOL.cv.Num 32)
            (HOL.cv.Pair (HOL.cv.Num 32)
              (HOL.cv.Pair (HOL.cv.Num 32)
                (HOL.cv.Pair (HOL.cv.Num 46)
                  (HOL.cv.Pair (HOL.cv.Num 103)
                    (HOL.cv.Pair (HOL.cv.Num 108)
                      (HOL.cv.Pair (HOL.cv.Num 111)
                        (HOL.cv.Pair (HOL.cv.Num 98)
                          (HOL.cv.Pair (HOL.cv.Num 108)
                            (HOL.cv.Pair (HOL.cv.Num 32)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 100)
                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                      (HOL.cv.Pair (HOL.cv.Num 108)
                                        (HOL.cv.Pair (HOL.cv.Num 40)
                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                            (HOL.cv.Pair (HOL.cv.Num 97)
                                              (HOL.cv.Pair (HOL.cv.Num 107)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                                    (HOL.cv.Pair (HOL.cv.Num 98)
                                                      (HOL.cv.Pair (HOL.cv.Num 105)
                                                        (HOL.cv.Pair (HOL.cv.Num 116)
                                                          (HOL.cv.Pair (HOL.cv.Num 109)
                                                            (HOL.cv.Pair (HOL.cv.Num 97)
                                                              (HOL.cv.Pair (HOL.cv.Num 112)
                                                                (HOL.cv.Pair (HOL.cv.Num 115)
                                                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                                                    (HOL.cv.Pair (HOL.cv.Num 98)
                                                                      (HOL.cv.Pair (HOL.cv.Num 117)
                                                                        (HOL.cv.Pair (HOL.cv.Num 102)
                                                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                                              (HOL.cv.Pair (HOL.cv.Num 114)
                                                                                (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 98)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 103)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 10)
                                                                                                (HOL.cv.Num
                                                                                                  0)))))))))))))))))))))))))))))))))))))))))))))))
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 0)
        (HOL.cv.Pair (HOL.cv.Num 99)
          (HOL.cv.Pair (HOL.cv.Num 100)
            (HOL.cv.Pair (HOL.cv.Num 101)
              (HOL.cv.Pair (HOL.cv.Num 99)
                (HOL.cv.Pair (HOL.cv.Num 108)
                  (HOL.cv.Pair (HOL.cv.Num 40)
                    (HOL.cv.Pair (HOL.cv.Num 99)
                      (HOL.cv.Pair (HOL.cv.Num 97)
                        (HOL.cv.Pair (HOL.cv.Num 107)
                          (HOL.cv.Pair (HOL.cv.Num 101)
                            (HOL.cv.Pair (HOL.cv.Num 95)
                              (HOL.cv.Pair (HOL.cv.Num 98)
                                (HOL.cv.Pair (HOL.cv.Num 105)
                                  (HOL.cv.Pair (HOL.cv.Num 116)
                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                        (HOL.cv.Pair (HOL.cv.Num 112)
                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                              (HOL.cv.Pair (HOL.cv.Num 98)
                                                (HOL.cv.Pair (HOL.cv.Num 117)
                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                    (HOL.cv.Pair (HOL.cv.Num 102)
                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                        (HOL.cv.Pair (HOL.cv.Num 114)
                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                            (HOL.cv.Pair (HOL.cv.Num 98)
                                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                                (HOL.cv.Pair (HOL.cv.Num 103)
                                                                  (HOL.cv.Pair (HOL.cv.Num 105)
                                                                    (HOL.cv.Pair (HOL.cv.Num 110)
                                                                      (HOL.cv.Pair (HOL.cv.Num 41)
                                                                        (HOL.cv.Pair (HOL.cv.Num 58)
                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                            (HOL.cv.Num
                                                                              0))))))))))))))))))))))))))))))))))))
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
                                  (HOL.cv.Pair (HOL.cv.Num 69)
                                    (HOL.cv.Pair (HOL.cv.Num 86)
                                      (HOL.cv.Pair (HOL.cv.Num 65)
                                        (HOL.cv.Pair (HOL.cv.Num 76)
                                          (HOL.cv.Pair (HOL.cv.Num 41)
                                            (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))))))))))))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (HOL.cv.Num 32)
              (HOL.cv.Pair (HOL.cv.Num 32)
                (HOL.cv.Pair (HOL.cv.Num 32)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 32)
                      (HOL.cv.Pair (HOL.cv.Num 46)
                        (HOL.cv.Pair (HOL.cv.Num 115)
                          (HOL.cv.Pair (HOL.cv.Num 112)
                            (HOL.cv.Pair (HOL.cv.Num 97)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 101)
                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                    (HOL.cv.Pair (HOL.cv.Num 68)
                                      (HOL.cv.Pair (HOL.cv.Num 65)
                                        (HOL.cv.Pair (HOL.cv.Num 84)
                                          (HOL.cv.Pair (HOL.cv.Num 65)
                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                              (HOL.cv.Pair (HOL.cv.Num 66)
                                                (HOL.cv.Pair (HOL.cv.Num 85)
                                                  (HOL.cv.Pair (HOL.cv.Num 70)
                                                    (HOL.cv.Pair (HOL.cv.Num 70)
                                                      (HOL.cv.Pair (HOL.cv.Num 69)
                                                        (HOL.cv.Pair (HOL.cv.Num 82)
                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                            (HOL.cv.Pair (HOL.cv.Num 83)
                                                              (HOL.cv.Pair (HOL.cv.Num 73)
                                                                (HOL.cv.Pair (HOL.cv.Num 90)
                                                                  (HOL.cv.Pair (HOL.cv.Num 69)
                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                      (HOL.cv.Num 0)))))))))))))))))))))))))))))))
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 35)
                (HOL.cv.Pair (HOL.cv.Num 101)
                  (HOL.cv.Pair (HOL.cv.Num 110)
                    (HOL.cv.Pair (HOL.cv.Num 100)
                      (HOL.cv.Pair (HOL.cv.Num 105)
                        (HOL.cv.Pair (HOL.cv.Num 102) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 32)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 32)
                      (HOL.cv.Pair (HOL.cv.Num 32)
                        (HOL.cv.Pair (HOL.cv.Num 32)
                          (HOL.cv.Pair (HOL.cv.Num 46)
                            (HOL.cv.Pair (HOL.cv.Num 103)
                              (HOL.cv.Pair (HOL.cv.Num 108)
                                (HOL.cv.Pair (HOL.cv.Num 111)
                                  (HOL.cv.Pair (HOL.cv.Num 98)
                                    (HOL.cv.Pair (HOL.cv.Num 108)
                                      (HOL.cv.Pair (HOL.cv.Num 32)
                                        (HOL.cv.Pair (HOL.cv.Num 99)
                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                              (HOL.cv.Pair (HOL.cv.Num 99)
                                                (HOL.cv.Pair (HOL.cv.Num 108)
                                                  (HOL.cv.Pair (HOL.cv.Num 40)
                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                                        (HOL.cv.Pair (HOL.cv.Num 107)
                                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                              (HOL.cv.Pair (HOL.cv.Num 98)
                                                                (HOL.cv.Pair (HOL.cv.Num 105)
                                                                  (HOL.cv.Pair (HOL.cv.Num 116)
                                                                    (HOL.cv.Pair (HOL.cv.Num 109)
                                                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                                                        (HOL.cv.Pair (HOL.cv.Num 112)
                                                                          (HOL.cv.Pair (HOL.cv.Num 115)
                                                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                                                              (HOL.cv.Pair (HOL.cv.Num 98)
                                                                                (HOL.cv.Pair (HOL.cv.Num 117)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 102)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 114)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Num 101)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 110)
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 100)
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 41)
                                                                                                    (HOL.cv.Pair
                                                                                                      (HOL.cv.Num 10)
                                                                                                      (HOL.cv.Num
                                                                                                        0)))))))))))))))))))))))))))))))))))))))))))))
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 99)
                    (HOL.cv.Pair (HOL.cv.Num 100)
                      (HOL.cv.Pair (HOL.cv.Num 101)
                        (HOL.cv.Pair (HOL.cv.Num 99)
                          (HOL.cv.Pair (HOL.cv.Num 108)
                            (HOL.cv.Pair (HOL.cv.Num 40)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 97)
                                  (HOL.cv.Pair (HOL.cv.Num 107)
                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                      (HOL.cv.Pair (HOL.cv.Num 95)
                                        (HOL.cv.Pair (HOL.cv.Num 98)
                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                            (HOL.cv.Pair (HOL.cv.Num 116)
                                              (HOL.cv.Pair (HOL.cv.Num 109)
                                                (HOL.cv.Pair (HOL.cv.Num 97)
                                                  (HOL.cv.Pair (HOL.cv.Num 112)
                                                    (HOL.cv.Pair (HOL.cv.Num 115)
                                                      (HOL.cv.Pair (HOL.cv.Num 95)
                                                        (HOL.cv.Pair (HOL.cv.Num 98)
                                                          (HOL.cv.Pair (HOL.cv.Num 117)
                                                            (HOL.cv.Pair (HOL.cv.Num 102)
                                                              (HOL.cv.Pair (HOL.cv.Num 102)
                                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                                  (HOL.cv.Pair (HOL.cv.Num 114)
                                                                    (HOL.cv.Pair (HOL.cv.Num 95)
                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                                                            (HOL.cv.Pair (HOL.cv.Num 41)
                                                                              (HOL.cv.Pair (HOL.cv.Num 58)
                                                                                (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                  (HOL.cv.Num
                                                                                    0))))))))))))))))))))))))))))))))))
                (HOL.cv.Num 0)))))))

/- HOL4: ∀cv.
    cv_export_code_buffer cv =
    cv$Pair
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 32)
            (cv$Pair (cv$Num 32)
               (cv$Pair (cv$Num 32)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 46)
                           (cv$Pair (cv$Num 103)
                              (cv$Pair (cv$Num 108)
                                 (cv$Pair (cv$Num 111)
                                    (cv$Pair (cv$Num 98)
                                       (cv$Pair (cv$Num 108)
                                          (cv$Pair (cv$Num 32)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 100)
                                                   (cv$Pair (cv$Num 101)
                                                      (cv$Pair (cv$Num 99)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 40)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 97)
                                                                     (cv$Pair (cv$Num 107)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 95)
                                                                              (cv$Pair (cv$Num 99)
                                                                                 (cv$Pair (cv$Num 111)
                                                                                    (cv$Pair (cv$Num 100)
                                                                                       (cv$Pair (cv$Num 101)
                                                                                          (cv$Pair (cv$Num 98)
                                                                                             (cv$Pair (cv$Num 117)
                                                                                                (cv$Pair (cv$Num 102)
                                                                                                   (cv$Pair (cv$Num 102)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 101)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 114)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  95)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     98)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        101)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           103)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              105)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 110)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    41)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       10)
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))))))))))))))))))))))))))))))))))))))))
      (cv$Pair
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 99)
               (cv$Pair (cv$Num 100)
                  (cv$Pair (cv$Num 101)
                     (cv$Pair (cv$Num 99)
                        (cv$Pair (cv$Num 108)
                           (cv$Pair (cv$Num 40)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 107)
                                       (cv$Pair (cv$Num 101)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 111)
                                                   (cv$Pair (cv$Num 100)
                                                      (cv$Pair (cv$Num 101)
                                                         (cv$Pair (cv$Num 98)
                                                            (cv$Pair (cv$Num 117)
                                                               (cv$Pair (cv$Num 102)
                                                                  (cv$Pair (cv$Num 102)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 114)
                                                                           (cv$Pair (cv$Num 95)
                                                                              (cv$Pair (cv$Num 98)
                                                                                 (cv$Pair (cv$Num 101)
                                                                                    (cv$Pair (cv$Num 103)
                                                                                       (cv$Pair (cv$Num 105)
                                                                                          (cv$Pair (cv$Num 110)
                                                                                             (cv$Pair (cv$Num 41)
                                                                                                (cv$Pair (cv$Num 58)
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Num 0))))))))))))))))))))))))))))))))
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
                                                   (cv$Pair (cv$Num 69)
                                                      (cv$Pair (cv$Num 86)
                                                         (cv$Pair (cv$Num 65)
                                                            (cv$Pair (cv$Num 76)
                                                               (cv$Pair (cv$Num 41) (cv$Pair (cv$Num 10) (cv$Num 0))))))))))))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 32)
                     (cv$Pair (cv$Num 32)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 46)
                                    (cv$Pair (cv$Num 115)
                                       (cv$Pair (cv$Num 112)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 101)
                                                   (cv$Pair (cv$Num 32)
                                                      (cv$Pair (cv$Num 67)
                                                         (cv$Pair (cv$Num 79)
                                                            (cv$Pair (cv$Num 68)
                                                               (cv$Pair (cv$Num 69)
                                                                  (cv$Pair (cv$Num 95)
                                                                     (cv$Pair (cv$Num 66)
                                                                        (cv$Pair (cv$Num 85)
                                                                           (cv$Pair (cv$Num 70)
                                                                              (cv$Pair (cv$Num 70)
                                                                                 (cv$Pair (cv$Num 69)
                                                                                    (cv$Pair (cv$Num 82)
                                                                                       (cv$Pair (cv$Num 95)
                                                                                          (cv$Pair (cv$Num 83)
                                                                                             (cv$Pair (cv$Num 73)
                                                                                                (cv$Pair (cv$Num 90)
                                                                                                   (cv$Pair (cv$Num 69)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 10)
                                                                                                         (cv$Num 0)))))))))))))))))))))))))))))))
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 35)
                        (cv$Pair (cv$Num 101)
                           (cv$Pair (cv$Num 110)
                              (cv$Pair (cv$Num 100)
                                 (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 10) (cv$Num 0)))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 32)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 32)
                                       (cv$Pair (cv$Num 46)
                                          (cv$Pair (cv$Num 112)
                                             (cv$Pair (cv$Num 50)
                                                (cv$Pair (cv$Num 97)
                                                   (cv$Pair (cv$Num 108)
                                                      (cv$Pair (cv$Num 105)
                                                         (cv$Pair (cv$Num 103)
                                                            (cv$Pair (cv$Num 110)
                                                               (cv$Pair (cv$Num 32)
                                                                  (cv$Pair (cv$Num 49)
                                                                     (cv$Pair (cv$Num 50)
                                                                        (cv$Pair (cv$Num 10) (cv$Num 0)))))))))))))))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 32)
                              (cv$Pair (cv$Num 32)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 32)
                                       (cv$Pair (cv$Num 32)
                                          (cv$Pair (cv$Num 46)
                                             (cv$Pair (cv$Num 103)
                                                (cv$Pair (cv$Num 108)
                                                   (cv$Pair (cv$Num 111)
                                                      (cv$Pair (cv$Num 98)
                                                         (cv$Pair (cv$Num 108)
                                                            (cv$Pair (cv$Num 32)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 100)
                                                                     (cv$Pair (cv$Num 101)
                                                                        (cv$Pair (cv$Num 99)
                                                                           (cv$Pair (cv$Num 108)
                                                                              (cv$Pair (cv$Num 40)
                                                                                 (cv$Pair (cv$Num 99)
                                                                                    (cv$Pair (cv$Num 97)
                                                                                       (cv$Pair (cv$Num 107)
                                                                                          (cv$Pair (cv$Num 101)
                                                                                             (cv$Pair (cv$Num 95)
                                                                                                (cv$Pair (cv$Num 99)
                                                                                                   (cv$Pair (cv$Num 111)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 100)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 101)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  98)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     117)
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
                                                                                                                                    95)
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
                                                                                                                                                41)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   10)
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))))))))))))))))))))))))))))))))))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 99)
                                 (cv$Pair (cv$Num 100)
                                    (cv$Pair (cv$Num 101)
                                       (cv$Pair (cv$Num 99)
                                          (cv$Pair (cv$Num 108)
                                             (cv$Pair (cv$Num 40)
                                                (cv$Pair (cv$Num 99)
                                                   (cv$Pair (cv$Num 97)
                                                      (cv$Pair (cv$Num 107)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 95)
                                                               (cv$Pair (cv$Num 99)
                                                                  (cv$Pair (cv$Num 111)
                                                                     (cv$Pair (cv$Num 100)
                                                                        (cv$Pair (cv$Num 101)
                                                                           (cv$Pair (cv$Num 98)
                                                                              (cv$Pair (cv$Num 117)
                                                                                 (cv$Pair (cv$Num 102)
                                                                                    (cv$Pair (cv$Num 102)
                                                                                       (cv$Pair (cv$Num 101)
                                                                                          (cv$Pair (cv$Num 114)
                                                                                             (cv$Pair (cv$Num 95)
                                                                                                (cv$Pair (cv$Num 101)
                                                                                                   (cv$Pair (cv$Num 110)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 100)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 41)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  58)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     10)
                                                                                                                  (cv$Num
                                                                                                                     0))))))))))))))))))))))))))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 32)
                                    (cv$Pair (cv$Num 32)
                                       (cv$Pair (cv$Num 32)
                                          (cv$Pair (cv$Num 32)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 46)
                                                   (cv$Pair (cv$Num 115)
                                                      (cv$Pair (cv$Num 112)
                                                         (cv$Pair (cv$Num 97)
                                                            (cv$Pair (cv$Num 99)
                                                               (cv$Pair (cv$Num 101)
                                                                  (cv$Pair (cv$Num 32)
                                                                     (cv$Pair (cv$Num 52)
                                                                        (cv$Pair (cv$Num 48)
                                                                           (cv$Pair (cv$Num 57)
                                                                              (cv$Pair (cv$Num 54)
                                                                                 (cv$Pair (cv$Num 10) (cv$Num 0)))))))))))))))))))
                              (cv$Num 0))))))))) -/
def cv_export_code_buffer (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair
    (HOL.cv.Pair (HOL.cv.Num 0)
      (HOL.cv.Pair (HOL.cv.Num 32)
        (HOL.cv.Pair (HOL.cv.Num 32)
          (HOL.cv.Pair (HOL.cv.Num 32)
            (HOL.cv.Pair (HOL.cv.Num 32)
              (HOL.cv.Pair (HOL.cv.Num 32)
                (HOL.cv.Pair (HOL.cv.Num 46)
                  (HOL.cv.Pair (HOL.cv.Num 103)
                    (HOL.cv.Pair (HOL.cv.Num 108)
                      (HOL.cv.Pair (HOL.cv.Num 111)
                        (HOL.cv.Pair (HOL.cv.Num 98)
                          (HOL.cv.Pair (HOL.cv.Num 108)
                            (HOL.cv.Pair (HOL.cv.Num 32)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 100)
                                  (HOL.cv.Pair (HOL.cv.Num 101)
                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                      (HOL.cv.Pair (HOL.cv.Num 108)
                                        (HOL.cv.Pair (HOL.cv.Num 40)
                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                            (HOL.cv.Pair (HOL.cv.Num 97)
                                              (HOL.cv.Pair (HOL.cv.Num 107)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                                    (HOL.cv.Pair (HOL.cv.Num 99)
                                                      (HOL.cv.Pair (HOL.cv.Num 111)
                                                        (HOL.cv.Pair (HOL.cv.Num 100)
                                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                                            (HOL.cv.Pair (HOL.cv.Num 98)
                                                              (HOL.cv.Pair (HOL.cv.Num 117)
                                                                (HOL.cv.Pair (HOL.cv.Num 102)
                                                                  (HOL.cv.Pair (HOL.cv.Num 102)
                                                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                                                      (HOL.cv.Pair (HOL.cv.Num 114)
                                                                        (HOL.cv.Pair (HOL.cv.Num 95)
                                                                          (HOL.cv.Pair (HOL.cv.Num 98)
                                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                                              (HOL.cv.Pair (HOL.cv.Num 103)
                                                                                (HOL.cv.Pair (HOL.cv.Num 105)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 10)
                                                                                        (HOL.cv.Num
                                                                                          0)))))))))))))))))))))))))))))))))))))))))))
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 0)
        (HOL.cv.Pair (HOL.cv.Num 99)
          (HOL.cv.Pair (HOL.cv.Num 100)
            (HOL.cv.Pair (HOL.cv.Num 101)
              (HOL.cv.Pair (HOL.cv.Num 99)
                (HOL.cv.Pair (HOL.cv.Num 108)
                  (HOL.cv.Pair (HOL.cv.Num 40)
                    (HOL.cv.Pair (HOL.cv.Num 99)
                      (HOL.cv.Pair (HOL.cv.Num 97)
                        (HOL.cv.Pair (HOL.cv.Num 107)
                          (HOL.cv.Pair (HOL.cv.Num 101)
                            (HOL.cv.Pair (HOL.cv.Num 95)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 111)
                                  (HOL.cv.Pair (HOL.cv.Num 100)
                                    (HOL.cv.Pair (HOL.cv.Num 101)
                                      (HOL.cv.Pair (HOL.cv.Num 98)
                                        (HOL.cv.Pair (HOL.cv.Num 117)
                                          (HOL.cv.Pair (HOL.cv.Num 102)
                                            (HOL.cv.Pair (HOL.cv.Num 102)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 114)
                                                  (HOL.cv.Pair (HOL.cv.Num 95)
                                                    (HOL.cv.Pair (HOL.cv.Num 98)
                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                        (HOL.cv.Pair (HOL.cv.Num 103)
                                                          (HOL.cv.Pair (HOL.cv.Num 105)
                                                            (HOL.cv.Pair (HOL.cv.Num 110)
                                                              (HOL.cv.Pair (HOL.cv.Num 41)
                                                                (HOL.cv.Pair (HOL.cv.Num 58)
                                                                  (HOL.cv.Pair (HOL.cv.Num 10)
                                                                    (HOL.cv.Num 0))))))))))))))))))))))))))))))))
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
                                  (HOL.cv.Pair (HOL.cv.Num 69)
                                    (HOL.cv.Pair (HOL.cv.Num 86)
                                      (HOL.cv.Pair (HOL.cv.Num 65)
                                        (HOL.cv.Pair (HOL.cv.Num 76)
                                          (HOL.cv.Pair (HOL.cv.Num 41)
                                            (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))))))))))))))))))))
        (HOL.cv.Pair
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (HOL.cv.Num 32)
              (HOL.cv.Pair (HOL.cv.Num 32)
                (HOL.cv.Pair (HOL.cv.Num 32)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 32)
                      (HOL.cv.Pair (HOL.cv.Num 46)
                        (HOL.cv.Pair (HOL.cv.Num 115)
                          (HOL.cv.Pair (HOL.cv.Num 112)
                            (HOL.cv.Pair (HOL.cv.Num 97)
                              (HOL.cv.Pair (HOL.cv.Num 99)
                                (HOL.cv.Pair (HOL.cv.Num 101)
                                  (HOL.cv.Pair (HOL.cv.Num 32)
                                    (HOL.cv.Pair (HOL.cv.Num 67)
                                      (HOL.cv.Pair (HOL.cv.Num 79)
                                        (HOL.cv.Pair (HOL.cv.Num 68)
                                          (HOL.cv.Pair (HOL.cv.Num 69)
                                            (HOL.cv.Pair (HOL.cv.Num 95)
                                              (HOL.cv.Pair (HOL.cv.Num 66)
                                                (HOL.cv.Pair (HOL.cv.Num 85)
                                                  (HOL.cv.Pair (HOL.cv.Num 70)
                                                    (HOL.cv.Pair (HOL.cv.Num 70)
                                                      (HOL.cv.Pair (HOL.cv.Num 69)
                                                        (HOL.cv.Pair (HOL.cv.Num 82)
                                                          (HOL.cv.Pair (HOL.cv.Num 95)
                                                            (HOL.cv.Pair (HOL.cv.Num 83)
                                                              (HOL.cv.Pair (HOL.cv.Num 73)
                                                                (HOL.cv.Pair (HOL.cv.Num 90)
                                                                  (HOL.cv.Pair (HOL.cv.Num 69)
                                                                    (HOL.cv.Pair (HOL.cv.Num 10)
                                                                      (HOL.cv.Num 0)))))))))))))))))))))))))))))))
          (HOL.cv.Pair
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 35)
                (HOL.cv.Pair (HOL.cv.Num 101)
                  (HOL.cv.Pair (HOL.cv.Num 110)
                    (HOL.cv.Pair (HOL.cv.Num 100)
                      (HOL.cv.Pair (HOL.cv.Num 105)
                        (HOL.cv.Pair (HOL.cv.Num 102) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 32)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 32)
                      (HOL.cv.Pair (HOL.cv.Num 32)
                        (HOL.cv.Pair (HOL.cv.Num 32)
                          (HOL.cv.Pair (HOL.cv.Num 46)
                            (HOL.cv.Pair (HOL.cv.Num 112)
                              (HOL.cv.Pair (HOL.cv.Num 50)
                                (HOL.cv.Pair (HOL.cv.Num 97)
                                  (HOL.cv.Pair (HOL.cv.Num 108)
                                    (HOL.cv.Pair (HOL.cv.Num 105)
                                      (HOL.cv.Pair (HOL.cv.Num 103)
                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                          (HOL.cv.Pair (HOL.cv.Num 32)
                                            (HOL.cv.Pair (HOL.cv.Num 49)
                                              (HOL.cv.Pair (HOL.cv.Num 50)
                                                (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))))))))))))
              (HOL.cv.Pair
                (HOL.cv.Pair (HOL.cv.Num 0)
                  (HOL.cv.Pair (HOL.cv.Num 32)
                    (HOL.cv.Pair (HOL.cv.Num 32)
                      (HOL.cv.Pair (HOL.cv.Num 32)
                        (HOL.cv.Pair (HOL.cv.Num 32)
                          (HOL.cv.Pair (HOL.cv.Num 32)
                            (HOL.cv.Pair (HOL.cv.Num 46)
                              (HOL.cv.Pair (HOL.cv.Num 103)
                                (HOL.cv.Pair (HOL.cv.Num 108)
                                  (HOL.cv.Pair (HOL.cv.Num 111)
                                    (HOL.cv.Pair (HOL.cv.Num 98)
                                      (HOL.cv.Pair (HOL.cv.Num 108)
                                        (HOL.cv.Pair (HOL.cv.Num 32)
                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                            (HOL.cv.Pair (HOL.cv.Num 100)
                                              (HOL.cv.Pair (HOL.cv.Num 101)
                                                (HOL.cv.Pair (HOL.cv.Num 99)
                                                  (HOL.cv.Pair (HOL.cv.Num 108)
                                                    (HOL.cv.Pair (HOL.cv.Num 40)
                                                      (HOL.cv.Pair (HOL.cv.Num 99)
                                                        (HOL.cv.Pair (HOL.cv.Num 97)
                                                          (HOL.cv.Pair (HOL.cv.Num 107)
                                                            (HOL.cv.Pair (HOL.cv.Num 101)
                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                (HOL.cv.Pair (HOL.cv.Num 99)
                                                                  (HOL.cv.Pair (HOL.cv.Num 111)
                                                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                        (HOL.cv.Pair (HOL.cv.Num 98)
                                                                          (HOL.cv.Pair (HOL.cv.Num 117)
                                                                            (HOL.cv.Pair (HOL.cv.Num 102)
                                                                              (HOL.cv.Pair (HOL.cv.Num 102)
                                                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                  (HOL.cv.Pair (HOL.cv.Num 114)
                                                                                    (HOL.cv.Pair (HOL.cv.Num 95)
                                                                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                                                                        (HOL.cv.Pair (HOL.cv.Num 110)
                                                                                          (HOL.cv.Pair (HOL.cv.Num 100)
                                                                                            (HOL.cv.Pair (HOL.cv.Num 41)
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 10)
                                                                                                (HOL.cv.Num
                                                                                                  0)))))))))))))))))))))))))))))))))))))))))
                (HOL.cv.Pair
                  (HOL.cv.Pair (HOL.cv.Num 0)
                    (HOL.cv.Pair (HOL.cv.Num 99)
                      (HOL.cv.Pair (HOL.cv.Num 100)
                        (HOL.cv.Pair (HOL.cv.Num 101)
                          (HOL.cv.Pair (HOL.cv.Num 99)
                            (HOL.cv.Pair (HOL.cv.Num 108)
                              (HOL.cv.Pair (HOL.cv.Num 40)
                                (HOL.cv.Pair (HOL.cv.Num 99)
                                  (HOL.cv.Pair (HOL.cv.Num 97)
                                    (HOL.cv.Pair (HOL.cv.Num 107)
                                      (HOL.cv.Pair (HOL.cv.Num 101)
                                        (HOL.cv.Pair (HOL.cv.Num 95)
                                          (HOL.cv.Pair (HOL.cv.Num 99)
                                            (HOL.cv.Pair (HOL.cv.Num 111)
                                              (HOL.cv.Pair (HOL.cv.Num 100)
                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                  (HOL.cv.Pair (HOL.cv.Num 98)
                                                    (HOL.cv.Pair (HOL.cv.Num 117)
                                                      (HOL.cv.Pair (HOL.cv.Num 102)
                                                        (HOL.cv.Pair (HOL.cv.Num 102)
                                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                                            (HOL.cv.Pair (HOL.cv.Num 114)
                                                              (HOL.cv.Pair (HOL.cv.Num 95)
                                                                (HOL.cv.Pair (HOL.cv.Num 101)
                                                                  (HOL.cv.Pair (HOL.cv.Num 110)
                                                                    (HOL.cv.Pair (HOL.cv.Num 100)
                                                                      (HOL.cv.Pair (HOL.cv.Num 41)
                                                                        (HOL.cv.Pair (HOL.cv.Num 58)
                                                                          (HOL.cv.Pair (HOL.cv.Num 10)
                                                                            (HOL.cv.Num 0))))))))))))))))))))))))))))))
                  (HOL.cv.Pair
                    (HOL.cv.Pair (HOL.cv.Num 0)
                      (HOL.cv.Pair (HOL.cv.Num 32)
                        (HOL.cv.Pair (HOL.cv.Num 32)
                          (HOL.cv.Pair (HOL.cv.Num 32)
                            (HOL.cv.Pair (HOL.cv.Num 32)
                              (HOL.cv.Pair (HOL.cv.Num 32)
                                (HOL.cv.Pair (HOL.cv.Num 46)
                                  (HOL.cv.Pair (HOL.cv.Num 115)
                                    (HOL.cv.Pair (HOL.cv.Num 112)
                                      (HOL.cv.Pair (HOL.cv.Num 97)
                                        (HOL.cv.Pair (HOL.cv.Num 99)
                                          (HOL.cv.Pair (HOL.cv.Num 101)
                                            (HOL.cv.Pair (HOL.cv.Num 32)
                                              (HOL.cv.Pair (HOL.cv.Num 52)
                                                (HOL.cv.Pair (HOL.cv.Num 48)
                                                  (HOL.cv.Pair (HOL.cv.Num 57)
                                                    (HOL.cv.Pair (HOL.cv.Num 54)
                                                      (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0)))))))))))))))))))
                    (HOL.cv.Num 0)))))))))

/- HOL4: ∀cv_m cv_t.
    cv_every_name' cv_m cv_t =
    cv_if (cv_EVERY_lam____MAP_FST_toAList_S (cv_map_fst (cv_toAList (cv_fst cv_t))) cv_m)
      (cv_EVERY_lam____MAP_FST_toAList_S (cv_map_fst (cv_toAList (cv_snd cv_t))) cv_m) (cv$Num 0) -/
def cv_every_name' (cv_m : cv) (cv_t : cv) : cv :=
  cv_if (cv_EVERY_lam____MAP_FST_toAList_S (cv_map_fst (cv_toAList (cv_fst cv_t))) cv_m)
    (cv_EVERY_lam____MAP_FST_toAList_S (cv_map_fst (cv_toAList (cv_snd cv_t))) cv_m) (cv.Num 0)

/- HOL4: ∀x_v y_labs.
    EVERY_lam_pair_CASE_lam_lam_LE x_v y_labs ⇔
    EVERY
      (λv1. case v1 of (v2,v3) => (let v4 = lookup v2 y_labs in case v4 of NONE => F | SOME v5 => lookup 0 v5 ≠ NONE))
      x_v -/
def EVERY_lam_pair_CASE_lam_lam_LE {α : Type} (x_v : List (Nat × Unit)) (y_labs : spt (spt α)) : Prop :=
  EVERY
    (fun v1 =>
      match v1 with
      | (v2, _) =>
        let v4 := lookup v2 y_labs;
        match v4 with
        | none => False
        | some v5 => ¬lookup 0 v5 = none)
    x_v

/- HOL4: ∀x_v.
    EVERY_lam_pair_CASE_lam_lam_CO x_v ⇔
    EVERY (λv0. case v0 of (v1,v2) => if is_phy_var v1 then v2 = v1 DIV 2 else T) x_v -/
def EVERY_lam_pair_CASE_lam_lam_CO (x_v : List (Nat × Nat)) : Prop :=
  EVERY
    (fun v0 =>
      match v0 with
      | (v1, v2) => if is_phy_var v1 then v2 = v1 / 2 else True)
    x_v

/- HOL4: ∀x_v y_v'. EVERY_lam___IN_LIST_TO_SET x_v y_v' ⇔ EVERY (λv4. ¬MEM v4 y_v') x_v -/
def EVERY_lam___IN_LIST_TO_SET (x_v : List Nat) (y_v' : List Nat) : Prop :=
  EVERY (fun v4 => ¬IN v4 (LIST_TO_SET y_v')) x_v

/- HOL4: ∀x_v y_m. EVERY_lam____MAP_FST_toAList_S x_v y_m ⇔ EVERY (λv0. y_m ≤ v0) x_v -/
def EVERY_lam____MAP_FST_toAList_S (x_v : List Nat) (y_m : Nat) : Prop := EVERY (fun v0 => y_m ≤ v0) x_v

/- HOL4: ∀x_v y_v. EVERY_keep_data_recordtype_kno x_v y_v ⇔ EVERY (keep_data y_v.to_canonical) x_v -/
def EVERY_keep_data_recordtype_kno (x_v : List Nat) (y_v : knowledge) : Prop :=
  EVERY (keep_data (word_cse.recordtype.knowledge.seldef.to_canonical y_v)) x_v

/- HOL4: from_backend_cv_con_check (ConCheck v0 v1) =
  cv$Pair (cv$Num 0)
    (cv$Pair (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0)
       (cv$Num v1)) ∧
  from_backend_cv_con_check (OpenCheck v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_list from_mlstring_mlstring_mlstring v0) (from_list from_backend_cv_con_check v1)) -/
def from_backend_cv_con_check : con_check → cv
  | con_check.ConCheck v0 v1 =>
    cv.Pair (cv.Num 0)
      (cv.Pair (from_namespace_namespace_id from_mlstring_mlstring_mlstring from_mlstring_mlstring_mlstring v0)
        (cv.Num v1))
  | con_check.OpenCheck v0 v1 =>
    cv.Pair (cv.Num 1) (cv.Pair (from_list from_mlstring_mlstring_mlstring v0) (from_list from_backend_cv_con_check v1))

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.len_bits cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.len_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_data_to_word_recordtype.config.seldef.tag_bits cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.tag_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_conf.
    cv_data_to_word_small_shift_length cv_conf =
    cv_add
      (cv_add (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf)
         (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf)) (cv$Num 1) -/
def cv_data_to_word_small_shift_length (cv_conf : cv) : cv :=
  cv_add
    (cv_add (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf)
      (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.pad_bits cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.pad_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_conf.
    cv_data_to_word_shift_length cv_conf =
    cv_add
      (cv_add
         (cv_add (cv_add (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.pad_bits cv_conf))
            (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf))
         (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf)) (cv$Num 1) -/
def cv_data_to_word_shift_length (cv_conf : cv) : cv :=
  cv_add
    (cv_add
      (cv_add (cv_add (cv.Num 1) (cv_data_to_word_recordtype.config.seldef.pad_bits cv_conf))
        (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf))
      (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf))
    (cv.Num 1)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.len_size cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.len_size (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_longdiv cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_longdiv (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_imul cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_imul (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_idiv cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_idiv (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_fp_tern cv_v =
    cv_if (cv_ispair cv_v)
      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_fp_tern (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_v =
    cv_if (cv_ispair cv_v)
      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_fp_ops (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.has_div cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.has_div (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.gc_kind cv_v =
    cv_if (cv_ispair cv_v)
      (cv_snd
         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
      (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.gc_kind (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_snd
      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_v =
    cv_if (cv_ispair cv_v)
      (cv_fst
         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
      (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.call_empty_ffi (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_fst
      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.be cv_v =
    cv_if (cv_ispair cv_v)
      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
      (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.be (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_recordtype.config.seldef.arch_width cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_data_to_word_recordtype.config.seldef.arch_width (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_data_to_word_lookup_word_op cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Pair (cv$Num 1) (cv$Num 0)))
         (cv$Pair (cv$Num 0) (cv$Num 4)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 0) (cv$Num 3)) (cv$Pair (cv$Num 0) (cv$Num 2))) -/
def cv_data_to_word_lookup_word_op (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Num 1) (cv.Num 0)))
      (cv.Pair (cv.Num 0) (cv.Num 4)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 0) (cv.Num 3)) (cv.Pair (cv.Num 0) (cv.Num 2)))

/- HOL4: (∀v0. from_data_to_word_data_to_word_word_op_type (Bitwise v0) = cv$Pair (cv$Num 0) (from_asm_asm_binop v0)) ∧
  ∀v0. from_data_to_word_data_to_word_word_op_type (Carried v0) = cv$Pair (cv$Num 1) (from_asm_asm_binop v0) -/
def from_data_to_word_data_to_word_word_op_type : word_op_type → cv
  | Bitwise v0 => cv.Pair (cv.Num 0) (from_asm_asm_binop v0)
  | Carried v0 => cv.Pair (cv.Num 1) (from_asm_asm_binop v0)

/- HOL4: ∀cv_v. cv_data_to_word_get_names cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_data_to_word_get_names (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_asm_arch_bytes cv_v = cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 8) (cv$Num 4) -/
def cv_asm_arch_bytes (cv_v : cv) : cv := cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 8) (cv.Num 4)

/- HOL4: ∀cv_v. cv_asm_arch_width_bits cv_v = cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 64) (cv$Num 32) -/
def cv_asm_arch_width_bits (cv_v : cv) : cv := cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 64) (cv.Num 32)

/- HOL4: ∀cv_aw cv_v.
    cv_data_to_word_get_gen_size cv_aw cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv_mul (cv_asm_arch_bytes cv_aw) (cv_fst cv_v)) (cv_exp (cv$Num 2) (cv_asm_arch_width_bits cv_aw)))
         (cv_mul (cv_asm_arch_bytes cv_aw) (cv_fst cv_v)) (cv_int_neg (cv_asm_arch_bytes cv_aw)))
      (cv_int_neg (cv_asm_arch_bytes cv_aw)) -/
def cv_data_to_word_get_gen_size (cv_aw : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv_mul (cv_asm_arch_bytes cv_aw) (cv_fst cv_v)) (cv_exp (cv.Num 2) (cv_asm_arch_width_bits cv_aw)))
      (cv_mul (cv_asm_arch_bytes cv_aw) (cv_fst cv_v)) (cv_int_neg (cv_asm_arch_bytes cv_aw)))
    (cv_int_neg (cv_asm_arch_bytes cv_aw))

/- HOL4: ∀cv_v.
    cv_data_to_word_fp_uop_inst cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_if (cv_lt (cv$Num 1) cv_v) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Num 0)))
         (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0)))) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 0))) -/
def cv_data_to_word_fp_uop_inst (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_if (cv_lt (cv.Num 1) cv_v) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Num 0)))
      (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 0))))
    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 0)))

/- HOL4: ∀cv_v. cv_data_to_word_fp_top_inst cv_v = cv$Pair (cv$Num 10) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 2))) -/
def cv_data_to_word_fp_top_inst (cv_v : cv) : cv :=
  cv.Pair (cv.Num 10) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 2)))

/- HOL4: ∀cv_v.
    cv_data_to_word_fp_cmp_inst cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1))))
            (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 0)))))
         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 0)))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1))))
         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 1))))) -/
def cv_data_to_word_fp_cmp_inst (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1))))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 0)))))
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 0)))))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1))))
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 1)))))

/- HOL4: ∀cv_v.
    cv_data_to_word_fp_bop_inst cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))
         (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1)))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))
         (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 1))))) -/
def cv_data_to_word_fp_bop_inst (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1))))
      (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1)))))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1))))
      (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 1)))))

/- HOL4: ∀cv_names.
    cv_data_to_word_adjust_set cv_names = cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___ad (cv_toAList cv_names)) -/
def cv_data_to_word_adjust_set (cv_names : cv) : cv :=
  cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___ad (cv_toAList cv_names))

/- HOL4: ∀cv_names.
    cv_data_to_word_adjust_sets cv_names = cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0)) (cv_data_to_word_adjust_set cv_names) -/
def cv_data_to_word_adjust_sets (cv_names : cv) : cv :=
  cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0)) (cv_data_to_word_adjust_set cv_names)

/- HOL4: ∀cv_v.
    cv_clos_to_bvl_recordtype.config.seldef.call_state cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_clos_to_bvl_recordtype.config.seldef.call_state (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_colour cv_v cv_t cv_ft.
    cv_check_partial_col' cv_colour cv_v cv_t cv_ft =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_lookup (cv_fst cv_v) cv_t
       in
         cv_if (cv_ispair cv0) (cv_check_partial_col' cv_colour (cv_snd cv_v) cv_t cv_ft)
           (let
              cv1 = cv_lookup (cv_word_alloc_total_colour cv_colour (cv_fst cv_v)) cv_ft
            in
              cv_if (cv_ispair cv1) (cv$Num 0)
                (cv_check_partial_col' cv_colour (cv_snd cv_v) (cv_insert (cv_fst cv_v) (cv$Num 0) cv_t)
                   (cv_insert (cv_word_alloc_total_colour cv_colour (cv_fst cv_v)) (cv$Num 0) cv_ft))))
      (cv$Pair (cv$Num 1) (cv$Pair cv_t cv_ft)) -/
def cv_check_partial_col' (cv_colour : cv) (cv_v : cv) (cv_t : cv) (cv_ft : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_lookup (cv_fst cv_v) cv_t;
    cv_if (cv_ispair cv0) (cv_check_partial_col' cv_colour (cv_snd cv_v) cv_t cv_ft)
      (let cv1 := cv_lookup (cv_word_alloc_total_colour cv_colour (cv_fst cv_v)) cv_ft;
      cv_if (cv_ispair cv1) (cv.Num 0)
        (cv_check_partial_col' cv_colour (cv_snd cv_v) (cv_insert (cv_fst cv_v) (cv.Num 0) cv_t)
          (cv_insert (cv_word_alloc_total_colour cv_colour (cv_fst cv_v)) (cv.Num 0) cv_ft))))
    (cv.Pair (cv.Num 1) (cv.Pair cv_t cv_ft))

/- HOL4: ∀cv_colour cv_t.
    cv_check_col' cv_colour cv_t =
    (let
       cv0 = cv_MAP_o_total_colour_FST_toAList (cv_toAList cv_t) cv_colour
     in
       cv_if (cv_ALL_DISTINCT cv0) (cv$Pair (cv$Num 1) (cv$Pair cv_t (cv_sptree_fromAList (cv_MAP_lam___one cv0))))
         (cv$Num 0)) -/
def cv_check_col' (cv_colour : cv) (cv_t : cv) : cv :=
  let cv0 := cv_MAP_o_total_colour_FST_toAList (cv_toAList cv_t) cv_colour;
  cv_if (cv_ALL_DISTINCT cv0) (cv.Pair (cv.Num 1) (cv.Pair cv_t (cv_sptree_fromAList (cv_MAP_lam___one cv0))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_live cv_flive cv_colour.
    cv_check_clash_tree' cv_colour cv_v cv_live cv_flive =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (let
            cv0 = cv_check_clash_tree' cv_colour (cv_snd (cv_snd cv_v)) cv_live cv_flive
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv_check_clash_tree' cv_colour (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
                 (cv$Num 0)) (cv$Num 0))
         (let
            cv0 = cv_check_clash_tree' cv_colour (cv_fst (cv_snd (cv_snd cv_v))) cv_live cv_flive
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_check_clash_tree' cv_colour (cv_snd (cv_snd (cv_snd cv_v))) cv_live cv_flive
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                            (cv_check_col' cv_colour (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv_check_partial_col' cv_colour
                               (cv_map_fst (cv_toAList (cv_difference (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))))
                               (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_check_col' cv_colour (cv_snd cv_v))
         (cv_if (cv_ispair cv_v)
            (let
               cv0 = cv_check_partial_col' cv_colour (cv_fst (cv_snd cv_v)) cv_live cv_flive
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 = cv_reg_alloc_numset_list_delete (cv_fst (cv_snd cv_v)) cv_live;
                    cv2 =
                      cv_reg_alloc_numset_list_delete (cv_MAP_total_colour (cv_fst (cv_snd cv_v)) cv_colour) cv_flive
                  in
                    cv_check_partial_col' cv_colour (cv_snd (cv_snd cv_v)) cv1 cv2) (cv$Num 0)) (cv$Num 0))) -/
def cv_check_clash_tree' (cv_colour : cv) (cv_v : cv) (cv_live : cv) (cv_flive : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (let cv0 := cv_check_clash_tree' cv_colour (cv_snd (cv_snd cv_v)) cv_live cv_flive;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_check_clash_tree' cv_colour (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))
          (cv.Num 0))
        (cv.Num 0))
      (let cv0 := cv_check_clash_tree' cv_colour (cv_fst (cv_snd (cv_snd cv_v))) cv_live cv_flive;
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (let cv1 := cv_check_clash_tree' cv_colour (cv_snd (cv_snd (cv_snd cv_v))) cv_live cv_flive;
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv_check_col' cv_colour (cv_snd (cv_fst (cv_snd cv_v))))
                (cv_check_partial_col' cv_colour
                  (cv_map_fst (cv_toAList (cv_difference (cv_fst (cv_snd cv1)) (cv_fst (cv_snd cv0)))))
                  (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_check_col' cv_colour (cv_snd cv_v))
      (cv_if (cv_ispair cv_v)
        (let cv0 := cv_check_partial_col' cv_colour (cv_fst (cv_snd cv_v)) cv_live cv_flive;
        cv_if (cv_ispair cv0)
          (let cv1 := cv_reg_alloc_numset_list_delete (cv_fst (cv_snd cv_v)) cv_live;
          let cv2 := cv_reg_alloc_numset_list_delete (cv_MAP_total_colour (cv_fst (cv_snd cv_v)) cv_colour) cv_flive;
          cv_check_partial_col' cv_colour (cv_snd (cv_snd cv_v)) cv1 cv2)
          (cv.Num 0))
        (cv.Num 0)))

/- HOL4: (∀v0 v1.
     from_reg_alloc_reg_alloc_clash_tree (Delta v0 v1) =
     cv$Pair (cv$Num 0) (cv$Pair (from_list cv$Num v0) (from_list cv$Num v1))) ∧
  (∀v0. from_reg_alloc_reg_alloc_clash_tree (Set v0) = cv$Pair (cv$Num 1) (from_sptree_sptree_spt from_unit v0)) ∧
  (∀v0 v1 v2.
     from_reg_alloc_reg_alloc_clash_tree (Branch v0 v1 v2) =
     cv$Pair (cv$Num 2)
       (cv$Pair (from_option (from_sptree_sptree_spt from_unit) v0)
          (cv$Pair (from_reg_alloc_reg_alloc_clash_tree v1) (from_reg_alloc_reg_alloc_clash_tree v2)))) ∧
  ∀v0 v1.
    from_reg_alloc_reg_alloc_clash_tree (Seq v0 v1) =
    cv$Pair (cv$Num 3) (cv$Pair (from_reg_alloc_reg_alloc_clash_tree v0) (from_reg_alloc_reg_alloc_clash_tree v1)) -/
def from_reg_alloc_reg_alloc_clash_tree : clash_tree → cv
  | Delta v0 v1 => cv.Pair (cv.Num 0) (cv.Pair (from_list cv.Num v0) (from_list cv.Num v1))
  | Set v0 => cv.Pair (cv.Num 1) (from_sptree_sptree_spt from_unit v0)
  | Branch v0 v1 v2 =>
    cv.Pair (cv.Num 2)
      (cv.Pair (from_option (from_sptree_sptree_spt from_unit) v0)
        (cv.Pair (from_reg_alloc_reg_alloc_clash_tree v1) (from_reg_alloc_reg_alloc_clash_tree v2)))
  | reg_alloc.Seq v0 v1 =>
    cv.Pair (cv.Num 3) (cv.Pair (from_reg_alloc_reg_alloc_clash_tree v0) (from_reg_alloc_reg_alloc_clash_tree v1))

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.next_name3 cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.next_name3 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.next_name2 cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.next_name2 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.next_name1 cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.next_name1 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.inlines (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv$Num 0) -/
def cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
    (cv.Num 0)

/- HOL4: ∀cv_h cv_l cv_n.
    cv_bit_SLICE cv_h cv_l cv_n =
    cv_sub (cv_mod cv_n (cv_exp (cv$Num 2) (cv_add cv_h (cv$Num 1)))) (cv_mod cv_n (cv_exp (cv$Num 2) cv_l)) -/
def cv_bit_SLICE (cv_h : cv) (cv_l : cv) (cv_n : cv) : cv :=
  cv_sub (cv_mod cv_n (cv_exp (cv.Num 2) (cv_add cv_h (cv.Num 1)))) (cv_mod cv_n (cv_exp (cv.Num 2) cv_l))

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.word_to_word_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.word_to_word_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_c cv_oracle.
    cv_backend_set_oracle cv_c cv_oracle =
    cv_if (cv_ispair cv_c)
      (cv$Pair (cv_fst cv_c)
         (cv$Pair (cv_fst (cv_snd cv_c))
            (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                  (cv$Pair
                     (let
                        cv0 =
                          cv_backend_recordtype.config.seldef.word_to_word_conf
                            (cv$Pair (cv_fst cv_c)
                               (cv$Pair (cv_fst (cv_snd cv_c))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                              (cv$Pair
                                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                                 (cv$Pair
                                                    (cv_fst
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                                                    (cv$Pair
                                                       (cv_fst
                                                          (cv_snd
                                                             (cv_snd
                                                                (cv_snd
                                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                                       (cv$Pair
                                                          (cv_fst
                                                             (cv_snd
                                                                (cv_snd
                                                                   (cv_snd
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                                          (cv_snd
                                                             (cv_snd
                                                                (cv_snd
                                                                   (cv_snd
                                                                      (cv_snd
                                                                         (cv_snd
                                                                            (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
                      in
                        cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) cv_oracle) (cv$Num 0))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                              (cv$Pair
                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                 (cv$Pair
                                    (cv_fst
                                       (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                    (cv_snd
                                       (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
      (cv$Num 0) -/
def cv_backend_set_oracle (cv_c : cv) (cv_oracle : cv) : cv :=
  cv_if (cv_ispair cv_c)
    (cv.Pair (cv_fst cv_c)
      (cv.Pair (cv_fst (cv_snd cv_c))
        (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
            (cv.Pair
              (let cv0 :=
                cv_backend_recordtype.config.seldef.word_to_word_conf
                  (cv.Pair (cv_fst cv_c)
                    (cv.Pair (cv_fst (cv_snd cv_c))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                                  (cv.Pair
                                    (cv_fst
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))));
              cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) cv_oracle) (cv.Num 0))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                        (cv_snd
                          (cv_snd
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.word_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.word_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.tap_conf cv_v =
    cv_if (cv_ispair cv_v)
      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.tap_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.symbols cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.symbols (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.stack_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.stack_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.lab_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.lab_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.exported cv_v =
    cv_if (cv_ispair cv_v)
      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.exported (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_recordtype.config.seldef.data_conf cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_backend_recordtype.config.seldef.data_conf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_ffinames_to_string_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v))) (cv_backend_ffinames_to_string_list (cv_snd cv_v))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv$Pair (cv_snd (cv_fst cv_v)) (cv_backend_ffinames_to_string_list (cv_snd cv_v))) (cv$Num 0))) (cv$Num 0) -/
def cv_backend_ffinames_to_string_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v))) (cv_backend_ffinames_to_string_list (cv_snd cv_v))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv.Pair (cv_snd (cv_fst cv_v)) (cv_backend_ffinames_to_string_list (cv_snd cv_v))) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_word_to_word_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_word_to_word_recordtype.config.seldef.reg_alg cv_x))
         (cv_list_enc_option_enc_o_sum_enc_ (cv_word_to_word_recordtype.config.seldef.col_oracle cv_x))) -/
def cv_backend_enc_dec_word_to_word_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_word_to_word_recordtype.config.seldef.reg_alg cv_x))
      (cv_list_enc_option_enc_o_sum_enc_ (cv_word_to_word_recordtype.config.seldef.col_oracle cv_x)))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_word_to_stack_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_word_to_stack_recordtype.config.seldef.bitmaps_length cv_x))
         (cv_sum_enc_list_enc_prod_enc_num_
            (cv_if (cv_sptree_wf (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x))
               (cv$Pair (cv$Num 0) (cv_toAList (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x)))
               (cv$Pair (cv$Num 1) (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x))))) -/
def cv_backend_enc_dec_word_to_stack_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_word_to_stack_recordtype.config.seldef.bitmaps_length cv_x))
      (cv_sum_enc_list_enc_prod_enc_num_
        (cv_if (cv_sptree_wf (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x))
          (cv.Pair (cv.Num 0) (cv_toAList (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x)))
          (cv.Pair (cv.Num 1) (cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_x)))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_stack_to_lab_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv_sum_enc_list_enc_prod_enc_num_
            (cv_if (cv_sptree_wf (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x))
               (cv$Pair (cv$Num 0) (cv_toAList (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x)))
               (cv$Pair (cv$Num 1) (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_bool_enc (cv_stack_to_lab_recordtype.config.seldef.jump cv_x))
               (cv_num_list_enc_dec_bool_enc (cv_stack_to_lab_recordtype.config.seldef.perf_calls cv_x))))) -/
def cv_backend_enc_dec_stack_to_lab_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv_sum_enc_list_enc_prod_enc_num_
        (cv_if (cv_sptree_wf (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x))
          (cv.Pair (cv.Num 0) (cv_toAList (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x)))
          (cv.Pair (cv.Num 1) (cv_stack_to_lab_recordtype.config.seldef.reg_names cv_x))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_bool_enc (cv_stack_to_lab_recordtype.config.seldef.jump cv_x))
          (cv_num_list_enc_dec_bool_enc (cv_stack_to_lab_recordtype.config.seldef.perf_calls cv_x)))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_source_to_flat_next_indices_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_num_enc (cv_source_to_flat_recordtype.next_indices.seldef.tidx cv_x))
               (cv_num_list_enc_dec_num_enc (cv_source_to_flat_recordtype.next_indices.seldef.eidx cv_x))))) -/
def cv_backend_enc_dec_source_to_flat_next_indices_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_source_to_flat_recordtype.next_indices.seldef.vidx cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_source_to_flat_recordtype.next_indices.seldef.tidx cv_x))
          (cv_num_list_enc_dec_num_enc (to_data_cv.cv_source_to_flat_recordtype.next_indices.seldef.eidx cv_x)))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_source_to_flat_environment_store_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_source_to_flat_recordtype.environment_store.seldef.next cv_x))
         (cv_sum_enc_list_enc_prod_enc_num__3
            (cv_if (cv_sptree_wf (cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x))
               (cv$Pair (cv$Num 0) (cv_toAList (cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x)))
               (cv$Pair (cv$Num 1) (cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x))))) -/
def cv_backend_enc_dec_source_to_flat_environment_store_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_source_to_flat_recordtype.environment_store.seldef.next cv_x))
      (cv_sum_enc_list_enc_prod_enc_num__3
        (cv_if (cv_sptree_wf (to_data_cv.cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x))
          (cv.Pair (cv.Num 0)
            (cv_toAList (to_data_cv.cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x)))
          (cv.Pair (cv.Num 1) (to_data_cv.cv_source_to_flat_recordtype.environment_store.seldef.env_gens cv_x)))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_flat_pattern_config_enc cv_x =
    cv_num_list_enc_dec_num_enc (cv_flat_pattern_recordtype.config.seldef.pat_heuristic cv_x) -/
def cv_backend_enc_dec_flat_pattern_config_enc (cv_x : cv) : cv :=
  cv_num_list_enc_dec_num_enc (cv_flat_pattern_recordtype.config.seldef.pat_heuristic cv_x)

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_source_to_flat_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv_backend_enc_dec_source_to_flat_next_indices_enc (cv_source_to_flat_recordtype.config.seldef.next cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv_backend_enc_dec_source_to_flat_environment_enc
                  (cv_source_to_flat_recordtype.config.seldef.mod_env cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv_backend_enc_dec_flat_pattern_config_enc
                        (cv_source_to_flat_recordtype.config.seldef.pattern_cfg cv_x))
                     (cv_backend_enc_dec_source_to_flat_environment_store_enc
                        (cv_source_to_flat_recordtype.config.seldef.envs cv_x))))))) -/
def cv_backend_enc_dec_source_to_flat_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv_backend_enc_dec_source_to_flat_next_indices_enc
        (to_data_cv.cv_source_to_flat_recordtype.config.seldef.next cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv_backend_enc_dec_source_to_flat_environment_enc
            (to_data_cv.cv_source_to_flat_recordtype.config.seldef.mod_env cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair
              (cv_backend_enc_dec_flat_pattern_config_enc
                (to_data_cv.cv_source_to_flat_recordtype.config.seldef.pattern_cfg cv_x))
              (cv_backend_enc_dec_source_to_flat_environment_store_enc
                (to_data_cv.cv_source_to_flat_recordtype.config.seldef.envs cv_x)))))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_presLang_tap_config_enc' cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0)))
      (cv$Num 0) -/
def cv_backend_enc_dec_presLang_tap_config_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_presLang_tap_config_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_presLang_tap_config_enc' cv_arg) -/
def cv_backend_enc_dec_presLang_tap_config_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_presLang_tap_config_enc' cv_arg)

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_lab_to_target_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv_sum_enc_list_enc_prod_enc_num__2
            (cv_if (cv_sptree_wf (cv_lab_to_target_recordtype.config.seldef.labels cv_x))
               (cv$Pair (cv$Num 0) (cv_toAList (cv_lab_to_target_recordtype.config.seldef.labels cv_x)))
               (cv$Pair (cv$Num 1) (cv_lab_to_target_recordtype.config.seldef.labels cv_x))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_list_enc_prod_enc_mlstring_enc (cv_lab_to_target_recordtype.config.seldef.sec_pos_len cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.config.seldef.pos cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.config.seldef.init_clock cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_option_enc_list_enc_ffi_ffinam
                                    (cv_lab_to_target_recordtype.config.seldef.ffi_names cv_x))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv_list_enc_lab_to_target_shmem_i
                                          (cv_lab_to_target_recordtype.config.seldef.shmem_extra cv_x))
                                       (cv_num_list_enc_dec_num_enc
                                          (cv_lab_to_target_recordtype.config.seldef.hash_size cv_x))))))))))))) -/
def cv_backend_enc_dec_lab_to_target_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv_sum_enc_list_enc_prod_enc_num__2
        (cv_if (cv_sptree_wf (cv_lab_to_target_recordtype.config.seldef.labels cv_x))
          (cv.Pair (cv.Num 0) (cv_toAList (cv_lab_to_target_recordtype.config.seldef.labels cv_x)))
          (cv.Pair (cv.Num 1) (cv_lab_to_target_recordtype.config.seldef.labels cv_x))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_list_enc_prod_enc_mlstring_enc (cv_lab_to_target_recordtype.config.seldef.sec_pos_len cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.config.seldef.pos cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.config.seldef.init_clock cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv_option_enc_list_enc_ffi_ffinam (cv_lab_to_target_recordtype.config.seldef.ffi_names cv_x))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv_list_enc_lab_to_target_shmem_i
                            (cv_lab_to_target_recordtype.config.seldef.shmem_extra cv_x))
                          (cv_num_list_enc_dec_num_enc
                            (cv_lab_to_target_recordtype.config.seldef.hash_size cv_x)))))))))))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_bvl_to_bvi_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv_num_list_enc_dec_bool_enc (cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.next_name1 cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.next_name2 cv_x))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv_num_list_enc_dec_num_enc
                                          (cv_bvl_to_bvi_recordtype.config.seldef.next_name3 cv_x))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_num_list_enc_dec_bool_enc
                                                (cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv_x))
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv_num_list_enc_dec_bool_enc
                                                      (cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv_x))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair
                                                         (cv_sum_enc_list_enc_prod_enc_num__6
                                                            (cv_if
                                                               (cv_sptree_wf
                                                                  (cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_x))
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_toAList
                                                                     (cv_bvl_to_bvi_recordtype.config.seldef.inlines
                                                                        cv_x)))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_x))))
                                                         (cv_sum_enc_list_enc_prod_enc_num__5
                                                            (cv_if
                                                               (cv_sptree_wf
                                                                  (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines
                                                                     cv_x))
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_toAList
                                                                     (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines
                                                                        cv_x)))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines
                                                                     cv_x))))))))))))))))))))) -/
def cv_backend_enc_dec_bvl_to_bvi_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.inline_size_limit cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.exp_cut cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair
              (cv_num_list_enc_dec_bool_enc (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.split_main_at_seq cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.next_name1 cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.next_name2 cv_x))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_num_list_enc_dec_num_enc (cv_bvl_to_bvi_recordtype.config.seldef.next_name3 cv_x))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_num_list_enc_dec_bool_enc
                                (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.do_tailrec cv_x))
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv_num_list_enc_dec_bool_enc
                                    (to_data_cv.cv_bvl_to_bvi_recordtype.config.seldef.do_tmc cv_x))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv_sum_enc_list_enc_prod_enc_num__6
                                        (cv_if (cv_sptree_wf (cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_x))
                                          (cv.Pair (cv.Num 0)
                                            (cv_toAList (cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_x)))
                                          (cv.Pair (cv.Num 1) (cv_bvl_to_bvi_recordtype.config.seldef.inlines cv_x))))
                                      (cv_sum_enc_list_enc_prod_enc_num__5
                                        (cv_if (cv_sptree_wf (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines cv_x))
                                          (cv.Pair (cv.Num 0)
                                            (cv_toAList (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines cv_x)))
                                          (cv.Pair (cv.Num 1)
                                            (cv_bvl_to_bvi_recordtype.config.seldef.bvi_inlines
                                              cv_x)))))))))))))))))))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_clos_to_bvl_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_num_enc (cv_clos_to_bvl_recordtype.config.seldef.start cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_num_list_enc_dec_bool_enc (cv_clos_to_bvl_recordtype.config.seldef.do_mti cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv_option_enc_clos_known_config_e (cv_clos_to_bvl_recordtype.config.seldef.known_conf cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_num_list_enc_dec_bool_enc (cv_clos_to_bvl_recordtype.config.seldef.do_call cv_x))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv_prod_enc_o_sum_enc_list_enc_pr
                                          (cv_clos_to_bvl_recordtype.config.seldef.call_state cv_x))
                                       (cv_num_list_enc_dec_num_enc
                                          (cv_clos_to_bvl_recordtype.config.seldef.max_app cv_x))))))))))))) -/
def cv_backend_enc_dec_clos_to_bvl_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.next_loc cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.start cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_num_list_enc_dec_bool_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.do_mti cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv_option_enc_clos_known_config_e
                    (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.known_conf cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv_num_list_enc_dec_bool_enc (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.do_call cv_x))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv_prod_enc_o_sum_enc_list_enc_pr (cv_clos_to_bvl_recordtype.config.seldef.call_state cv_x))
                          (cv_num_list_enc_dec_num_enc
                            (to_data_cv.cv_clos_to_bvl_recordtype.config.seldef.max_app cv_x)))))))))))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_asm_arch_width_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_asm_arch_width_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_asm_arch_width_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_asm_arch_width_enc' cv_arg) -/
def cv_backend_enc_dec_asm_arch_width_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_asm_arch_width_enc' cv_arg)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_data_to_word_gc_kind_enc' cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 2) (cv$Pair (cv_list_enc'_num_enc' (cv_snd cv_v)) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_data_to_word_gc_kind_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 2) (cv.Pair (cv_list_enc'_num_enc' (cv_snd cv_v)) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_data_to_word_gc_kind_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_data_to_word_gc_kind_enc' cv_arg) -/
def cv_backend_enc_dec_data_to_word_gc_kind_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_data_to_word_gc_kind_enc' cv_arg)

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_data_to_word_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.tag_bits cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.len_bits cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.pad_bits cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.len_size cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_backend_enc_dec_asm_arch_width_enc
                                    (cv_data_to_word_recordtype.config.seldef.arch_width cv_x))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv_num_list_enc_dec_bool_enc
                                          (cv_data_to_word_recordtype.config.seldef.has_div cv_x))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_num_list_enc_dec_bool_enc
                                                (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_x))
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv_num_list_enc_dec_bool_enc
                                                      (cv_data_to_word_recordtype.config.seldef.has_imul cv_x))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair
                                                         (cv_num_list_enc_dec_bool_enc
                                                            (cv_data_to_word_recordtype.config.seldef.has_idiv cv_x))
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair
                                                               (cv_num_list_enc_dec_bool_enc
                                                                  (cv_data_to_word_recordtype.config.seldef.has_fp_ops
                                                                     cv_x))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair
                                                                     (cv_num_list_enc_dec_bool_enc
                                                                        (cv_data_to_word_recordtype.config.seldef.has_fp_tern
                                                                           cv_x))
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair
                                                                           (cv_num_list_enc_dec_bool_enc
                                                                              (cv_data_to_word_recordtype.config.seldef.be
                                                                                 cv_x))
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair
                                                                                 (cv_num_list_enc_dec_bool_enc
                                                                                    (cv_data_to_word_recordtype.config.seldef.call_empty_ffi
                                                                                       cv_x))
                                                                                 (cv_backend_enc_dec_data_to_word_gc_kind_enc
                                                                                    (cv_data_to_word_recordtype.config.seldef.gc_kind
                                                                                       cv_x))))))))))))))))))))))))))) -/
def cv_backend_enc_dec_data_to_word_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.tag_bits cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.len_bits cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.pad_bits cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_num_list_enc_dec_num_enc (cv_data_to_word_recordtype.config.seldef.len_size cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv_backend_enc_dec_asm_arch_width_enc (cv_data_to_word_recordtype.config.seldef.arch_width cv_x))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_num_list_enc_dec_bool_enc (cv_data_to_word_recordtype.config.seldef.has_div cv_x))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_num_list_enc_dec_bool_enc (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_x))
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv_num_list_enc_dec_bool_enc
                                    (cv_data_to_word_recordtype.config.seldef.has_imul cv_x))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv_num_list_enc_dec_bool_enc
                                        (cv_data_to_word_recordtype.config.seldef.has_idiv cv_x))
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair
                                          (cv_num_list_enc_dec_bool_enc
                                            (cv_data_to_word_recordtype.config.seldef.has_fp_ops cv_x))
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair
                                              (cv_num_list_enc_dec_bool_enc
                                                (cv_data_to_word_recordtype.config.seldef.has_fp_tern cv_x))
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair
                                                  (cv_num_list_enc_dec_bool_enc
                                                    (cv_data_to_word_recordtype.config.seldef.be cv_x))
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair
                                                      (cv_num_list_enc_dec_bool_enc
                                                        (cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_x))
                                                      (cv_backend_enc_dec_data_to_word_gc_kind_enc
                                                        (cv_data_to_word_recordtype.config.seldef.gc_kind
                                                          cv_x)))))))))))))))))))))))))))

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_backend_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_backend_enc_dec_source_to_flat_config_enc (cv_backend_recordtype.config.seldef.source_conf cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_backend_enc_dec_clos_to_bvl_config_enc (cv_backend_recordtype.config.seldef.clos_conf cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv_backend_enc_dec_bvl_to_bvi_config_enc (cv_backend_recordtype.config.seldef.bvl_conf cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv_backend_enc_dec_data_to_word_config_enc
                              (cv_backend_recordtype.config.seldef.data_conf cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_backend_enc_dec_word_to_word_config_enc
                                    (cv_backend_recordtype.config.seldef.word_to_word_conf cv_x))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv_backend_enc_dec_word_to_stack_config_enc
                                          (cv_backend_recordtype.config.seldef.word_conf cv_x))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_backend_enc_dec_stack_to_lab_config_enc
                                                (cv_backend_recordtype.config.seldef.stack_conf cv_x))
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv_backend_enc_dec_lab_to_target_config_enc
                                                      (cv_backend_recordtype.config.seldef.lab_conf cv_x))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair
                                                         (cv_list_enc_prod_enc_mlstring_enc
                                                            (cv_backend_recordtype.config.seldef.symbols cv_x))
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair
                                                               (cv_backend_enc_dec_presLang_tap_config_enc
                                                                  (cv_backend_recordtype.config.seldef.tap_conf cv_x))
                                                               (cv_list_enc_mlstring_enc_recordty
                                                                  (cv_backend_recordtype.config.seldef.exported cv_x))))))))))))))))))))) -/
def cv_backend_enc_dec_backend_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv_backend_enc_dec_source_to_flat_config_enc (to_data_cv.cv_backend_recordtype.config.seldef.source_conf cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv_backend_enc_dec_clos_to_bvl_config_enc (to_data_cv.cv_backend_recordtype.config.seldef.clos_conf cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair
              (cv_backend_enc_dec_bvl_to_bvi_config_enc (to_data_cv.cv_backend_recordtype.config.seldef.bvl_conf cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv_backend_enc_dec_data_to_word_config_enc (cv_backend_recordtype.config.seldef.data_conf cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv_backend_enc_dec_word_to_word_config_enc
                        (cv_backend_recordtype.config.seldef.word_to_word_conf cv_x))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv_backend_enc_dec_word_to_stack_config_enc
                            (cv_backend_recordtype.config.seldef.word_conf cv_x))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_backend_enc_dec_stack_to_lab_config_enc
                                (cv_backend_recordtype.config.seldef.stack_conf cv_x))
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv_backend_enc_dec_lab_to_target_config_enc
                                    (cv_backend_recordtype.config.seldef.lab_conf cv_x))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv_list_enc_prod_enc_mlstring_enc
                                        (cv_backend_recordtype.config.seldef.symbols cv_x))
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair
                                          (cv_backend_enc_dec_presLang_tap_config_enc
                                            (cv_backend_recordtype.config.seldef.tap_conf cv_x))
                                          (cv_list_enc_mlstring_enc_recordty
                                            (cv_backend_recordtype.config.seldef.exported cv_x)))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_backend_enc_dec_encode_backend_config cv_c =
    cv_num_list_enc_dec_rev_nums_to_chars
      (cv_num_list_enc_dec_append_rev (cv_backend_enc_dec_backend_config_enc cv_c) (cv$Num 0)) (cv$Num 0) -/
def cv_backend_enc_dec_encode_backend_config (cv_c : cv) : cv :=
  cv_num_list_enc_dec_rev_nums_to_chars
    (cv_num_list_enc_dec_append_rev (cv_backend_enc_dec_backend_config_enc cv_c) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_c cv_data cv_v.
    cv_backend_asm_attach_bitmaps cv_c cv_data cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 =
              cv_backend_ffinames_to_string_list
                (cv_misc_the (cv$Num 0) (cv_lab_to_target_recordtype.config.seldef.ffi_names (cv_snd (cv_snd cv_v))));
            cv1 = cv_lab_to_target_recordtype.config.seldef.sec_pos_len (cv_snd (cv_snd cv_v))
          in
            cv$Pair (cv$Num 1)
              (cv$Pair (cv_fst (cv_snd cv_v))
                 (cv$Pair (cv_LENGTH (cv_fst (cv_snd cv_v)))
                    (cv$Pair cv_data
                       (cv$Pair (cv_LENGTH cv_data)
                          (cv$Pair cv0
                             (cv$Pair
                                (cv_LENGTH
                                   (cv_lab_to_target_recordtype.config.seldef.shmem_extra (cv_snd (cv_snd cv_v))))
                                (cv$Pair cv1
                                   (cv_backend_enc_dec_encode_backend_config
                                      (cv_if (cv_ispair cv_c)
                                         (cv$Pair (cv_fst cv_c)
                                            (cv$Pair (cv_fst (cv_snd cv_c))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                                        (cv$Pair
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                                           (cv$Pair
                                                              (cv_fst
                                                                 (cv_snd
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                                              (cv$Pair (cv_snd (cv_snd cv_v))
                                                                 (cv$Pair cv1
                                                                    (cv$Pair
                                                                       (cv_fst
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_snd cv_c))))))))))
                                                                       (cv_snd
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_snd cv_c))))))))))))))))))))
                                         (cv$Num 0))))))))))) (cv$Num 0)) (cv$Num 0) -/
def cv_backend_asm_attach_bitmaps (cv_c : cv) (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 :=
        cv_backend_ffinames_to_string_list
          (cv_misc_the (cv.Num 0) (cv_lab_to_target_recordtype.config.seldef.ffi_names (cv_snd (cv_snd cv_v))));
      let cv1 := cv_lab_to_target_recordtype.config.seldef.sec_pos_len (cv_snd (cv_snd cv_v));
      cv.Pair (cv.Num 1)
        (cv.Pair (cv_fst (cv_snd cv_v))
          (cv.Pair (cv_LENGTH (cv_fst (cv_snd cv_v)))
            (cv.Pair cv_data
              (cv.Pair (cv_LENGTH cv_data)
                (cv.Pair cv0
                  (cv.Pair (cv_LENGTH (cv_lab_to_target_recordtype.config.seldef.shmem_extra (cv_snd (cv_snd cv_v))))
                    (cv.Pair cv1
                      (cv_backend_enc_dec_encode_backend_config
                        (cv_if (cv_ispair cv_c)
                          (cv.Pair (cv_fst cv_c)
                            (cv.Pair (cv_fst (cv_snd cv_c))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                        (cv.Pair (cv_snd (cv_snd cv_v))
                                          (cv.Pair cv1
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
                          (cv.Num 0)))))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_a cv_offset cv_i.
    cv_asm_offset_ok cv_a cv_offset cv_i =
    (let
       cv0 = cv_offset
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_if (cv_int_lt cv_i (cv_fst cv0)) (cv$Num 0) (cv$Num 1))
            (cv_if (cv_if (cv_int_lt (cv_snd cv0) cv_i) (cv$Num 0) (cv$Num 1))
               (cv_eq (cv_int_mod cv_i (cv_exp (cv$Num 2) cv_a)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_asm_offset_ok (cv_a : cv) (cv_offset : cv) (cv_i : cv) : cv :=
  let cv0 := cv_offset;
  cv_if (cv_ispair cv0)
    (cv_if (cv_if (cv_int_lt cv_i (cv_fst cv0)) (cv.Num 0) (cv.Num 1))
      (cv_if (cv_if (cv_int_lt (cv_snd cv0) cv_i) (cv.Num 0) (cv.Num 1))
        (cv_eq (cv_int_mod cv_i (cv_exp (cv.Num 2) cv_a)) (cv.Num 0)) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_offset cv_w.
    cv_asm_int_offset_ok cv_offset cv_w =
    (let
       cv0 = cv_offset
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_if (cv_int_lt cv_w (cv_fst cv0)) (cv$Num 0) (cv$Num 1))
            (cv_if (cv_int_lt (cv_snd cv0) cv_w) (cv$Num 0) (cv$Num 1)) (cv$Num 0)) (cv$Num 0)) -/
def cv_asm_int_offset_ok (cv_offset : cv) (cv_w : cv) : cv :=
  let cv0 := cv_offset;
  cv_if (cv_ispair cv0)
    (cv_if (cv_if (cv_int_lt cv_w (cv_fst cv0)) (cv.Num 0) (cv.Num 1))
      (cv_if (cv_int_lt (cv_snd cv0) cv_w) (cv.Num 0) (cv.Num 1)) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v. cv_asm_arch_shift cv_v = cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 3) (cv$Num 2) -/
def cv_asm_arch_shift (cv_v : cv) : cv := cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 3) (cv.Num 2)

/- HOL4: ∀cv_colour cv_names.
    cv_apply_nummaps_key' cv_colour cv_names =
    cv$Pair (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList (cv_fst cv_names)) cv_colour))
      (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList (cv_snd cv_names)) cv_colour)) -/
def cv_apply_nummaps_key' (cv_colour : cv) (cv_names : cv) : cv :=
  cv.Pair (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList (cv_fst cv_names)) cv_colour))
    (cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList (cv_snd cv_names)) cv_colour))

/- HOL4: ∀cv_colour cv_names.
    cv_apply_nummap_key' cv_colour cv_names =
    cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList cv_names) cv_colour) -/
def cv_apply_nummap_key' (cv_colour : cv) (cv_names : cv) : cv :=
  cv_sptree_fromAList (cv_MAP_lam_pair_CASE_lam_lam___to (cv_toAList cv_names) cv_colour)

/- HOL4: ∀cv_v.
    cv_adjust_vars cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_data_to_word_adjust_var (cv_fst cv_v)) (cv_adjust_vars (cv_snd cv_v)))
      (cv$Num 0) -/
def cv_adjust_vars (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_data_to_word_adjust_var (cv_fst cv_v)) (cv_adjust_vars (cv_snd cv_v))) (cv.Num 0)

end backend_cv
