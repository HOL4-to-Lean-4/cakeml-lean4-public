import CakeML.CvTranslator.Generated.BackendWordCv4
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
    cv_data_to_word_StringCmpLoop_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 1) (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Pair (cv$Num 10) (cv$Num 0)))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Num 0))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 15)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0)))))
                                                   (cv$Num 0))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 38))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair (cv$Num 8)
                                                                                 (cv$Pair (cv$Num 10) (cv$Num 0)))))))
                                                                  (cv$Num 0))))))))))))))))))))) -/
def cv_data_to_word_StringCmpLoop_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 6)
        (cv.Pair
          (cv.Pair (cv.Num 1) (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 10) (cv.Num 0)))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Num 0))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                                (cv.Pair
                                  (cv.Pair (cv.Num 15)
                                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0)))))
                                  (cv.Num 0))))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 6)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 38))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 6)
                                                    (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 10) (cv.Num 0)))))))
                                            (cv.Num 0)))))))))))))))))))))

/- HOL4: ∀cv_v0 cv_v cv_offset cv_c.
    cv_data_to_word_StoreEach cv_c cv_v cv_v0 cv_offset =
    cv_if (cv_ispair cv_v0)
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 6)
               (cv$Pair
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) cv_v) (cv$Pair (cv$Pair (cv$Num 0) cv_offset) (cv$Num 0)))))
                  (cv_fst cv_v0)))
            (cv_data_to_word_StoreEach cv_c cv_v (cv_snd cv_v0)
               (cv_add cv_offset (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))
      (cv$Num 0) -/
def cv_data_to_word_StoreEach (cv_c : cv) (cv_v : cv) (cv_v0 : cv) (cv_offset : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) cv_v) (cv.Pair (cv.Pair (cv.Num 0) cv_offset) (cv.Num 0)))))
            (cv_fst cv_v0)))
        (cv_data_to_word_StoreEach cv_c cv_v (cv_snd cv_v0)
          (cv_add cv_offset
            (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))
    (cv.Num 0)

/- HOL4: ∀cv_r1 cv_r2 cv_r3 cv_ws cv_v.
    cv_data_to_word_StoreAnyConsts cv_r1 cv_r2 cv_r3 cv_ws cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 =
           cv$Pair (cv$Num 9)
             (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) cv_r2)))
                (cv$Pair (cv$Num 3)
                   (cv$Pair cv_r1
                      (cv_if (cv_fst cv_v)
                         (cv$Pair (cv$Num 4)
                            (cv$Pair (cv$Num 0)
                               (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv_v))
                                  (cv$Pair (cv$Pair (cv$Num 1) cv_r3) (cv$Num 0))))) (cv$Pair (cv$Num 0) (cv_snd cv_v))))))
       in
         cv_if (cv_NULL cv_ws) cv0
           (cv$Pair (cv$Num 9)
              (cv$Pair (cv$Pair (cv$Num 13) (cv$Pair cv_r2 (cv$Pair cv_r3 (cv$Pair cv_r2 (cv$Pair cv_r3 cv_ws))))) cv0)))
      (cv$Num 0) -/
def cv_data_to_word_StoreAnyConsts (cv_r1 : cv) (cv_r2 : cv) (cv_r3 : cv) (cv_ws : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 :=
      cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) cv_r2)))
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_r1
              (cv_if (cv_fst cv_v)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Pair (cv.Pair (cv.Num 1) cv_r3) (cv.Num 0)))))
                (cv.Pair (cv.Num 0) (cv_snd cv_v))))));
    cv_if (cv_NULL cv_ws) cv0
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 13) (cv.Pair cv_r2 (cv.Pair cv_r3 (cv.Pair cv_r2 (cv.Pair cv_r3 cv_ws))))) cv0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_bits.
    cv_data_to_word_SmallnumDivLoop cv_bits cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv$Pair (cv$Num 9)
           (cv$Pair
              (cv_data_to_word_list_Seq
                 (cv$Pair
                    (cv$Pair (cv$Num 3)
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 4)
                             (cv$Pair (cv$Num 0)
                                (cv$Pair (cv_data_to_word_ShiftVar cv_bits (cv$Num 0) (cv$Num 3) (cv$Num 1))
                                   (cv$Pair
                                      (cv_data_to_word_ShiftVar cv_bits (cv$Num 1) (cv$Num 5)
                                         (cv_sub cv_bits (cv$Num 1))) (cv$Num 0)))))))
                    (cv$Pair
                       (cv$Pair (cv$Num 3)
                          (cv$Pair (cv$Num 5) (cv_data_to_word_ShiftVar cv_bits (cv$Num 0) (cv$Num 5) (cv$Num 1))))
                       (cv$Pair
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv$Num 1) (cv_data_to_word_ShiftVar cv_bits (cv$Num 0) (cv$Num 1) (cv$Num 1))))
                          (cv$Pair
                             (cv$Pair (cv$Num 10)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 7))
                                         (cv$Pair (cv$Num 0)
                                            (cv_data_to_word_list_Seq
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv$Num 1)
                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 7)) (cv$Num 0)))))))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 3)
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv$Num 4)
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                                     (cv$Num 0))))))))) (cv$Num 0))))))
              (cv_data_to_word_SmallnumDivLoop cv_bits cv0))) (cv$Num 0) -/
def cv_data_to_word_SmallnumDivLoop : cv → cv → cv
  | cv_bits, cv_v =>
    if h : c2b (cv_lt (cv.Num 0) cv_v) then
      let cv0 := cv_sub cv_v (cv.Num 1);
      cv.Pair (cv.Num 9)
        (cv.Pair
          (cv_data_to_word_list_Seq
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_data_to_word_ShiftVar cv_bits (cv.Num 0) (cv.Num 3) (cv.Num 1))
                        (cv.Pair (cv_data_to_word_ShiftVar cv_bits (cv.Num 1) (cv.Num 5) (cv_sub cv_bits (cv.Num 1)))
                          (cv.Num 0)))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5) (cv_data_to_word_ShiftVar cv_bits (cv.Num 0) (cv.Num 5) (cv.Num 1))))
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1) (cv_data_to_word_ShiftVar cv_bits (cv.Num 0) (cv.Num 1) (cv.Num 1))))
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7))
                            (cv.Pair (cv.Num 0)
                              (cv_data_to_word_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7)) (cv.Num 0)))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                    (cv.Num 0)))))))))
                    (cv.Num 0))))))
          (cv_data_to_word_SmallnumDivLoop cv_bits cv0))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_c.
    cv_data_to_word_SmallnumUnsignedDiv cv_c =
    cv_if (cv_data_to_word_recordtype.config.seldef.has_div cv_c)
      (cv_data_to_word_list_Seq
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 5) (cv$Num 7))))))
            (cv$Pair
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 7)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0))))))) (cv$Num 0)))))
      (cv_if (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
         (cv_data_to_word_list_Seq
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Num 7))))))))
                  (cv$Num 0))))
         (cv_data_to_word_list_Seq
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 0))))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Pair
                     (cv_data_to_word_SmallnumDivLoop
                        (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0)))))) -/
def cv_data_to_word_SmallnumUnsignedDiv (cv_c : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_div cv_c)
    (cv_data_to_word_list_Seq
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 5) (cv.Num 7))))))
        (cv.Pair
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 7)))))))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5)) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
            (cv.Num 0)))))
    (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
      (cv_data_to_word_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 7))))))))
            (cv.Num 0))))
      (cv_data_to_word_list_Seq
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 0))))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Pair
              (cv_data_to_word_SmallnumDivLoop
                (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (cv.Num 0))))))

/- HOL4: ∀cv_c cv_dest cv_v1 cv_v2.
    cv_data_to_word_SmallnumMul cv_c cv_dest cv_v1 cv_v2 =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 1)
               (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 2)
                  (cv_data_to_word_adjust_var cv_v1) (cv$Num 1))))
         (cv$Pair
            (cv_if (cv_data_to_word_recordtype.config.seldef.has_imul cv_c)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 8)
                        (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 3)))))))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))))))))
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 1) (cv$Num 1))))
               (cv$Num 0)))) -/
def cv_data_to_word_SmallnumMul (cv_c : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 1)
          (cv_data_to_word_ShiftVar
            (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 2)
            (cv_data_to_word_adjust_var cv_v1) (cv.Num 1))))
      (cv.Pair
        (cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_imul cv_c)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 8)
                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 3)))))))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))))))))
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 1) (cv.Num 1))))
          (cv.Num 0))))

/- HOL4: ∀cv_c.
    cv_data_to_word_SmallnumDivMod cv_c =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                       (cv$Pair
                                          (cv_data_to_word_ShiftVar
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 2)
                                             (cv$Num 2) (cv$Num 1)) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv_data_to_word_ShiftVar
                                 (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                 (cv$Num 2) (cv$Num 2) (cv$Num 1)))))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                          (cv$Pair
                                             (cv_data_to_word_ShiftVar
                                                (cv_asm_arch_width_bits
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (cv$Num 2) (cv$Num 4) (cv$Num 1)) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 7)
                                 (cv_data_to_word_ShiftVar
                                    (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                    (cv$Num 2) (cv$Num 4) (cv$Num 1)))))))))
            (cv$Pair (cv_data_to_word_SmallnumUnsignedDiv cv_c)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 3)
                        (cv_data_to_word_ShiftVar
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv$Num 0) (cv$Num 3) (cv$Num 1))))
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Num 0))))))) (cv$Num 0))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Num 0)))))))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
                                          (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                          (cv$Pair (cv$Num 0)
                                             (cv_data_to_word_list_Seq
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Num 0)))))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                  (cv$Pair
                                                                     (cv_data_to_word_list_Seq
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 1)) (cv$Num 0)))))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 3))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 4))
                                                                                                (cv$Num 0)))))))
                                                                              (cv$Num 0)))) (cv$Num 0)))))) (cv$Num 0)))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 1)
                                       (cv_data_to_word_ShiftVar
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 0)
                                          (cv$Num 1) (cv$Num 1)))) (cv$Num 0)))))))))) -/
def cv_data_to_word_SmallnumDivMod (cv_c : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                          (cv.Pair
                            (cv_data_to_word_ShiftVar
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 2) (cv.Num 2) (cv.Num 1))
                            (cv.Num 0)))))))
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv_data_to_word_ShiftVar
                      (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                      (cv.Num 2) (cv.Num 2) (cv.Num 1)))))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                            (cv.Pair
                              (cv_data_to_word_ShiftVar
                                (cv_asm_arch_width_bits
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                (cv.Num 2) (cv.Num 4) (cv.Num 1))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 7)
                      (cv_data_to_word_ShiftVar
                        (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv.Num 2) (cv.Num 4) (cv.Num 1)))))))))
        (cv.Pair (cv_data_to_word_SmallnumUnsignedDiv cv_c)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 3)
                (cv_data_to_word_ShiftVar
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                  (cv.Num 0) (cv.Num 3) (cv.Num 1))))
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Num 0)))))))
                        (cv.Num 0))))))
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Num 0)))))))
                (cv.Pair
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
                            (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                            (cv.Pair (cv.Num 0)
                              (cv_data_to_word_list_Seq
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Num 0)))))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 5)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                            (cv.Pair
                                              (cv_data_to_word_list_Seq
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv.Num 4)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 0)
                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Num 0)))))))
                                                    (cv.Num 0))))
                                              (cv.Num 0))))))
                                    (cv.Num 0)))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 1)
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 0) (cv.Num 1) (cv.Num 1))))
                      (cv.Num 0))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_SmallnumDivMod_code cv_c =
    cv_if (cv_data_to_word_recordtype.config.seldef.has_idiv cv_c) (cv$Num 0)
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv_data_to_word_SmallnumDivMod cv_c)
            (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0))))))) -/
def cv_data_to_word_SmallnumDivMod_code (cv_c : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv cv_c) (cv.Num 0)
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv_data_to_word_SmallnumDivMod cv_c)
        (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0)))))))

/- HOL4: ∀cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_SmallnumDivCall cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 7)
            (cv$Pair (cv$Num 8)
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Num 0)))
                        (cv$Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                           (cv$Pair (cv$Num 0) (cv$Pair cv_secn cv_l)))))
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 37))
                     (cv$Pair
                        (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                           (cv$Pair (cv_data_to_word_adjust_var cv_v2) (cv$Num 0))) (cv$Num 0))))))
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv_if cv_is_mod (cv$Num 3) (cv$Num 1)))
                     (cv$Num 0)))) (cv$Num 0))) -/
def cv_data_to_word_SmallnumDivCall (cv_is_mod : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 7)
        (cv.Pair (cv.Num 8)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Num 0)))
                (cv.Pair (cv_data_to_word_adjust_sets (cv_data_to_word_get_names cv_names))
                  (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 37))
              (cv.Pair
                (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Pair (cv_data_to_word_adjust_var cv_v2) (cv.Num 0)))
                (cv.Num 0))))))
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv_if cv_is_mod (cv.Num 3) (cv.Num 1)))
              (cv.Num 0))))
        (cv.Num 0)))

/- HOL4: ∀cv_is_mod cv_v1 cv_v2.
    cv_data_to_word_SmallDivMod cv_is_mod cv_v1 cv_v2 =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_v1) (cv_data_to_word_adjust_var cv_v2)))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                        (cv$Pair (cv$Num 0)
                           (cv_data_to_word_list_Seq
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v2))
                                                   (cv$Num 0)))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                (cv$Pair
                                                   (cv_if cv_is_mod
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv_data_to_word_adjust_var cv_v2))
                                                                        (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0))))))))
                                                   (cv$Num 0)))))) (cv$Num 0))))))))) (cv$Num 0))) -/
def cv_data_to_word_SmallDivMod (cv_is_mod : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv_data_to_word_adjust_var cv_v2)))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                (cv.Pair (cv.Num 0)
                  (cv_data_to_word_list_Seq
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2)) (cv.Num 0)))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                (cv.Pair
                                  (cv_if cv_is_mod
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v2))
                                                (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0))))))))
                                  (cv.Num 0))))))
                        (cv.Num 0)))))))))
        (cv.Num 0)))

/- HOL4: ∀cv_c cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2.
    cv_data_to_word_SmallnumDiv cv_c cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2 =
    cv_if (cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv_data_to_word_SmallDivMod cv_is_mod cv_v1 cv_v2)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_data_to_word_adjust_var cv_dest)
                  (cv_if cv_is_mod (cv$Pair (cv$Num 1) (cv$Num 3))
                     (cv_data_to_word_ShiftVar
                        (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 0)
                        (cv$Num 1) (cv$Num 1)))))))
      (cv_data_to_word_SmallnumDivCall cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2) -/
def cv_data_to_word_SmallnumDiv (cv_c : cv) (cv_is_mod : cv) (cv_secn : cv) (cv_l : cv) (cv_dest : cv) (cv_names : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_idiv cv_c)
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv_data_to_word_SmallDivMod cv_is_mod cv_v1 cv_v2)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_data_to_word_adjust_var cv_dest)
            (cv_if cv_is_mod (cv.Pair (cv.Num 1) (cv.Num 3))
              (cv_data_to_word_ShiftVar
                (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv.Num 0) (cv.Num 1) (cv.Num 1)))))))
    (cv_data_to_word_SmallnumDivCall cv_is_mod cv_secn cv_l cv_dest cv_names cv_v1 cv_v2)

/- HOL4: ∀cv_cmp cv_dest cv_v1 cv_v2.
    cv_data_to_word_SmallnumCompare cv_cmp cv_dest cv_v1 cv_v2 =
    cv$Pair (cv$Num 10)
      (cv$Pair cv_cmp
         (cv$Pair (cv_data_to_word_adjust_var cv_v1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_adjust_var cv_v2))
               (cv$Pair
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 2))))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_data_to_word_adjust_var cv_dest) (cv$Pair (cv$Num 0) (cv$Num 0)))))))) -/
def cv_data_to_word_SmallnumCompare (cv_cmp : cv) (cv_dest : cv) (cv_v1 : cv) (cv_v2 : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair cv_cmp
      (cv.Pair (cv_data_to_word_adjust_var cv_v1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_adjust_var cv_v2))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 2))))
            (cv.Pair (cv.Num 3) (cv.Pair (cv_data_to_word_adjust_var cv_dest) (cv.Pair (cv.Num 0) (cv.Num 0))))))))

/- HOL4: ∀cv_i. cv_data_to_word_Smallnum cv_i = cv_int_mul (cv$Num 2) cv_i -/
def cv_data_to_word_Smallnum (cv_i : cv) : cv := cv_int_mul (cv.Num 2) cv_i

/- HOL4: ∀cv_e cv_n.
    cv_data_to_word_SmallLsr cv_e cv_n =
    cv_if (cv_sub cv_n (cv$Num 0)) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv_e (cv$Pair (cv$Num 0) cv_n))))
      cv_e -/
def cv_data_to_word_SmallLsr (cv_e : cv) (cv_n : cv) : cv :=
  cv_if (cv_sub cv_n (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv_e (cv.Pair (cv.Num 0) cv_n)))) cv_e

/- HOL4: ∀cv_c cv_n cv_names.
    cv_data_to_word_SilentFFI cv_c cv_n cv_names =
    cv_if (cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_c)
      (cv_data_to_word_list_Seq
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair cv_n (cv$Pair (cv$Num 0) (cv$Num 0))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 7)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 2) (cv$Num 3))))
                  (cv$Pair
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                           (cv$Pair (cv$Num 7) (cv$Pair cv_n (cv$Pair (cv$Num 9) (cv$Pair cv_n cv_names)))))) (cv$Num 0))))))
      (cv$Num 0) -/
def cv_data_to_word_SilentFFI (cv_c : cv) (cv_n : cv) (cv_names : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.call_empty_ffi cv_c)
    (cv_data_to_word_list_Seq
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair cv_n (cv.Pair (cv.Num 0) (cv.Num 0))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 7)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))))
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 2) (cv.Num 3))))
            (cv.Pair
              (cv.Pair (cv.Num 23)
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0))
                  (cv.Pair (cv.Num 7) (cv.Pair cv_n (cv.Pair (cv.Num 9) (cv.Pair cv_n cv_names))))))
              (cv.Num 0))))))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_sh cv_e cv_k.
    cv_data_to_word_ShiftW8 cv_bits cv_sh cv_e cv_k =
    cv_if (cv_lt (cv$Num 1) cv_sh)
      (cv_if (cv_lt (cv$Num 2) cv_sh)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 3)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 1) (cv$Pair cv_e (cv$Pair (cv$Num 0) (cv$Num 1))))) cv_k)))
                           (cv$Pair (cv$Num 0) (cv$Num 1)))))
                  (cv$Pair
                     (cv$Pair (cv$Num 5)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair cv_e (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 9))))))
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 8)) (cv$Pair cv_k (cv$Num 0))))))))
                              (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 9)))))) (cv$Num 0)))))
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
                                          (cv$Pair cv_e (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 9)))))) cv_k)))
                           (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 8)))))) (cv$Pair (cv$Num 0) (cv$Num 1))))))
      (cv_if (cv_lt (cv$Num 0) cv_sh)
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair cv_e (cv$Pair (cv$Num 0) (cv$Num 1))))) cv_k)))
                  (cv$Pair (cv$Num 0) (cv$Num 1)))))
         (cv$Pair (cv$Num 5)
            (cv$Pair (cv$Num 1)
               (cv$Pair
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 0) (cv$Pair cv_e (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 9)))))) cv_k)))
                  (cv$Pair (cv$Num 0) (cv_sub cv_bits (cv$Num 9))))))) -/
def cv_data_to_word_ShiftW8 (cv_bits : cv) (cv_sh : cv) (cv_e : cv) (cv_k : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_sh)
    (cv_if (cv_lt (cv.Num 2) cv_sh)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 3)
          (cv.Pair
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv_e (cv.Pair (cv.Num 0) (cv.Num 1)))))
                        cv_k)))
                  (cv.Pair (cv.Num 0) (cv.Num 1)))))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 1)
                  (cv.Pair
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 0) (cv.Pair cv_e (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 9))))))
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8)) (cv.Pair cv_k (cv.Num 0))))))))
                    (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 9))))))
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
                          (cv.Pair (cv.Num 0) (cv.Pair cv_e (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 9))))))
                        cv_k)))
                  (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 8))))))
            (cv.Pair (cv.Num 0) (cv.Num 1))))))
    (cv_if (cv_lt (cv.Num 0) cv_sh)
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair cv_e (cv.Pair (cv.Num 0) (cv.Num 1)))))
                  cv_k)))
            (cv.Pair (cv.Num 0) (cv.Num 1)))))
      (cv.Pair (cv.Num 5)
        (cv.Pair (cv.Num 1)
          (cv.Pair
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 0) (cv.Pair cv_e (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 9))))))
                  cv_k)))
            (cv.Pair (cv.Num 0) (cv_sub cv_bits (cv.Num 9)))))))

/- HOL4: ∀cv_dest cv_cmp cv_r cv_ri.
    cv_data_to_word_SetBool cv_dest cv_cmp cv_r cv_ri =
    cv$Pair (cv$Num 10)
      (cv$Pair cv_cmp
         (cv$Pair cv_r
            (cv$Pair cv_ri
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair cv_dest (cv$Pair (cv$Num 0) (cv$Num 2))))
                  (cv$Pair (cv$Num 3) (cv$Pair cv_dest (cv$Pair (cv$Num 0) (cv$Num 0)))))))) -/
def cv_data_to_word_SetBool (cv_dest : cv) (cv_cmp : cv) (cv_r : cv) (cv_ri : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair cv_cmp
      (cv.Pair cv_r
        (cv.Pair cv_ri
          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair cv_dest (cv.Pair (cv.Num 0) (cv.Num 2))))
            (cv.Pair (cv.Num 3) (cv.Pair cv_dest (cv.Pair (cv.Num 0) (cv.Num 0))))))))

/- HOL4: ∀cv_neq.
    cv_data_to_word_ScanByte_step cv_neq =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Num 0))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv_if cv_neq (cv$Num 4) (cv$Num 0))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                        (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0)))) (cv$Num 0))))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0))))))) (cv$Num 0)))))) -/
def cv_data_to_word_ScanByte_step (cv_neq : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Num 0))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv_if cv_neq (cv.Num 4) (cv.Num 0))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
                (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0)))) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
              (cv.Num 0))))))

/- HOL4: ∀cv_neq.
    cv_data_to_word_ScanByte_tail_code cv_neq =
    cv$Pair (cv$Num 11)
      (cv$Pair
         (cv_insert (cv$Num 0) (cv$Num 0)
            (cv_insert (cv$Num 2) (cv$Num 0)
               (cv_insert (cv$Num 4) (cv$Num 0)
                  (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 6)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                        (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                           (cv_data_to_word_ScanByte_step cv_neq))))))
            (cv_insert (cv$Num 0) (cv$Num 0)
               (cv_insert (cv$Num 2) (cv$Num 0)
                  (cv_insert (cv$Num 4) (cv$Num 0)
                     (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0)))))))) -/
def cv_data_to_word_ScanByte_tail_code (cv_neq : cv) : cv :=
  cv.Pair (cv.Num 11)
    (cv.Pair
      (cv_insert (cv.Num 0) (cv.Num 0)
        (cv_insert (cv.Num 2) (cv.Num 0)
          (cv_insert (cv.Num 4) (cv.Num 0)
            (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 6)
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
                  (cv_data_to_word_ScanByte_step cv_neq))))))
        (cv_insert (cv.Num 0) (cv.Num 0)
          (cv_insert (cv.Num 2) (cv.Num 0)
            (cv_insert (cv.Num 4) (cv.Num 0)
              (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0))))))))

/- HOL4: ∀cv_c cv_neq.
    cv_data_to_word_ScanByte_word_body cv_c cv_neq =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 1) (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
               (cv$Pair (cv$Pair (cv$Num 16) (cv$Num 0))
                  (cv_data_to_word_list_Seq
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10)) (cv$Num 0)))))))
                        (cv$Pair
                           (cv_if cv_neq
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                          (cv$Pair (cv$Pair (cv$Num 16) (cv$Num 0)) (cv$Num 0))))))
                              (cv_data_to_word_list_Seq
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_if
                                                                     (cv_eq
                                                                        (cv_asm_arch_bytes
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c)) (cv$Num 4)) (cv$Num 16843009)
                                                                     (cv$Num 72340172838076673))) (cv$Num 0)))))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                               (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1)))
                                                                  (cv$Num 0))))) (cv$Num 0)))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 7)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 1)
                                                      (cv_int_mul (cv$Num 128)
                                                         (cv_if
                                                            (cv_eq
                                                               (cv_asm_arch_bytes
                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                     cv_c)) (cv$Num 4)) (cv$Num 16843009)
                                                            (cv$Num 72340172838076673))))
                                                   (cv$Pair (cv$Pair (cv$Num 16) (cv$Num 0)) (cv$Num 0)))))) (cv$Num 0)))))
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv_asm_arch_bytes
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                (cv$Num 0)))))))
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
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 0)
                                                         (cv_mul (cv$Num 2)
                                                            (cv_asm_arch_bytes
                                                               (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                                      (cv$Num 0))))))) (cv$Num 0))))))))))) -/
def cv_data_to_word_ScanByte_word_body (cv_c : cv) (cv_neq : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Num 6)
        (cv.Pair
          (cv.Pair (cv.Num 1) (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
          (cv.Pair (cv.Pair (cv.Num 16) (cv.Num 0))
            (cv_data_to_word_list_Seq
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10)) (cv.Num 0)))))))
                (cv.Pair
                  (cv_if cv_neq
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                            (cv.Pair (cv.Pair (cv.Num 16) (cv.Num 0)) (cv.Num 0))))))
                    (cv_data_to_word_list_Seq
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv_if
                                              (cv_eq
                                                (cv_asm_arch_bytes
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (cv.Num 4))
                                              (cv.Num 16843009) (cv.Num 72340172838076673)))
                                          (cv.Num 0)))))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                          (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1))) (cv.Num 0)))))
                                    (cv.Num 0)))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 7)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv_int_mul (cv.Num 128)
                                      (cv_if
                                        (cv_eq
                                          (cv_asm_arch_bytes
                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                          (cv.Num 4))
                                        (cv.Num 16843009) (cv.Num 72340172838076673))))
                                  (cv.Pair (cv.Pair (cv.Num 16) (cv.Num 0)) (cv.Num 0))))))
                          (cv.Num 0)))))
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
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 8)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv_mul (cv.Num 2)
                                        (cv_asm_arch_bytes
                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))
                                    (cv.Num 0)))))))
                        (cv.Num 0)))))))))))

/- HOL4: ∀cv_c cv_neq.
    cv_data_to_word_ScanByte_bulk cv_c cv_neq =
    cv$Pair (cv$Num 9)
      (cv$Pair
         (cv$Pair (cv$Num 11)
            (cv$Pair
               (cv_insert (cv$Num 10) (cv$Num 0)
                  (cv_insert (cv$Num 0) (cv$Num 0)
                     (cv_insert (cv$Num 2) (cv$Num 0)
                        (cv_insert (cv$Num 4) (cv$Num 0)
                           (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0)))))))
               (cv$Pair (cv_data_to_word_ScanByte_word_body cv_c cv_neq)
                  (cv_insert (cv$Num 0) (cv$Num 0)
                     (cv_insert (cv$Num 2) (cv$Num 0)
                        (cv_insert (cv$Num 4) (cv$Num 0)
                           (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0)))))))))
         (cv_data_to_word_ScanByte_tail_code cv_neq)) -/
def cv_data_to_word_ScanByte_bulk (cv_c : cv) (cv_neq : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair
      (cv.Pair (cv.Num 11)
        (cv.Pair
          (cv_insert (cv.Num 10) (cv.Num 0)
            (cv_insert (cv.Num 0) (cv.Num 0)
              (cv_insert (cv.Num 2) (cv.Num 0)
                (cv_insert (cv.Num 4) (cv.Num 0)
                  (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0)))))))
          (cv.Pair (cv_data_to_word_ScanByte_word_body cv_c cv_neq)
            (cv_insert (cv.Num 0) (cv.Num 0)
              (cv_insert (cv.Num 2) (cv.Num 0)
                (cv_insert (cv.Num 4) (cv.Num 0)
                  (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0)))))))))
      (cv_data_to_word_ScanByte_tail_code cv_neq))

/- HOL4: ∀cv_c cv_neq.
    cv_data_to_word_ScanByte_code cv_c cv_neq =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 11)
            (cv$Pair
               (cv_insert (cv$Num 0) (cv$Num 0)
                  (cv_insert (cv$Num 2) (cv$Num 0)
                     (cv_insert (cv$Num 4) (cv$Num 0)
                        (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0))))))
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv_int_add
                                                   (cv_asm_arch_bytes
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                   (cv_int_neg (cv$Num 1))))
                                             (cv$Pair (cv$Pair (cv$Num 16) (cv$Num 0))
                                                (cv_data_to_word_ScanByte_step cv_neq)))))))))))
                  (cv_insert (cv$Num 0) (cv$Num 0)
                     (cv_insert (cv$Num 2) (cv$Num 0)
                        (cv_insert (cv$Num 4) (cv$Num 0)
                           (cv_insert (cv$Num 6) (cv$Num 0) (cv_insert (cv$Num 8) (cv$Num 0) (cv$Num 0)))))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 6)
                     (cv$Pair
                        (cv$Pair (cv$Num 1)
                           (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                        (cv$Pair (cv_data_to_word_ScanByte_tail_code cv_neq)
                           (cv_data_to_word_list_Seq
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                            (cv$Pair (cv$Num 0) (cv$Num 8))))) (cv$Num 0)))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10))
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10))
                                                               (cv$Pair (cv$Num 0) (cv$Num 16))))) (cv$Num 0)))))))
                                    (cv$Pair
                                       (cv_if
                                          (cv_eq
                                             (cv_asm_arch_bytes
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 4))
                                          (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 10))
                                                                     (cv$Pair (cv$Num 0) (cv$Num 32))))) (cv$Num 0))))))))
                                       (cv$Pair (cv_data_to_word_ScanByte_bulk cv_c cv_neq) (cv$Num 0)))))))))))
            (cv$Num 0))) -/
def cv_data_to_word_ScanByte_code (cv_c : cv) (cv_neq : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 11)
        (cv.Pair
          (cv_insert (cv.Num 0) (cv.Num 0)
            (cv_insert (cv.Num 2) (cv.Num 0)
              (cv_insert (cv.Num 4) (cv.Num 0)
                (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0))))))
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                    (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv_int_add
                                  (cv_asm_arch_bytes
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                  (cv_int_neg (cv.Num 1))))
                              (cv.Pair (cv.Pair (cv.Num 16) (cv.Num 0)) (cv_data_to_word_ScanByte_step cv_neq)))))))))))
            (cv_insert (cv.Num 0) (cv.Num 0)
              (cv_insert (cv.Num 2) (cv.Num 0)
                (cv_insert (cv.Num 4) (cv.Num 0)
                  (cv_insert (cv.Num 6) (cv.Num 0) (cv_insert (cv.Num 8) (cv.Num 0) (cv.Num 0)))))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 6)
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                (cv.Pair (cv_data_to_word_ScanByte_tail_code cv_neq)
                  (cv_data_to_word_list_Seq
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv.Num 0) (cv.Num 8)))))
                                  (cv.Num 0)))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10)) (cv.Pair (cv.Num 0) (cv.Num 16)))))
                                    (cv.Num 0)))))))
                        (cv.Pair
                          (cv_if
                            (cv_eq
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 4))
                            (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 10)
                                (cv.Pair (cv.Num 4)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 5)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 10))
                                              (cv.Pair (cv.Num 0) (cv.Num 32)))))
                                        (cv.Num 0))))))))
                          (cv.Pair (cv_data_to_word_ScanByte_bulk cv_c cv_neq) (cv.Num 0)))))))))))
        (cv.Num 0)))

/- HOL4: ∀cv_c. cv_data_to_word_ScanNeq_code cv_c = cv_data_to_word_ScanByte_code cv_c (cv$Num 1) -/
def cv_data_to_word_ScanNeq_code (cv_c : cv) : cv := cv_data_to_word_ScanByte_code cv_c (cv.Num 1)

/- HOL4: ∀cv_c. cv_data_to_word_ScanEq_code cv_c = cv_data_to_word_ScanByte_code cv_c (cv$Num 0) -/
def cv_data_to_word_ScanEq_code (cv_c : cv) : cv := cv_data_to_word_ScanByte_code cv_c (cv.Num 0)

/- HOL4: ∀cv_c.
    cv_data_to_word_Replicate_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 0)
                                             (cv_asm_arch_bytes
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0)))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Num 4)))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))))
                                    (cv$Pair (cv$Num 8)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                (cv$Num 0))))))))))))))) -/
def cv_data_to_word_Replicate_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                            (cv.Num 0)))))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Num 4)))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 6)
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
                        (cv.Pair (cv.Num 8)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                (cv.Num 0)))))))))))))))

/- HOL4: ∀cv_c cv_limit cv_names.
    cv_data_to_word_AllocVar cv_c cv_limit cv_names =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Pair (cv$Num 1) cv_limit)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
                                          (cv$Pair (cv$Num 0)
                                             (cv_asm_arch_shift
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
                           (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1))))))))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2)) (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 0)) (cv$Num 0)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                              (cv$Pair
                                 (cv_data_to_word_list_Seq
                                    (cv$Pair
                                       (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
                                          (cv$Pair (cv_fst (cv_data_to_word_adjust_sets cv_names))
                                             (cv_insert (cv$Num 1) (cv$Num 0)
                                                (cv_snd (cv_data_to_word_adjust_sets cv_names)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 12)
                                             (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_sets cv_names)))
                                          (cv$Pair
                                             (cv_data_to_word_SilentFFI cv_c (cv$Num 3)
                                                (cv_data_to_word_adjust_sets cv_names)) (cv$Num 0))))) (cv$Num 0))))))
                  (cv$Num 0))))) -/
def cv_data_to_word_AllocVar (cv_c : cv) (cv_limit : cv) (cv_names : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
      (cv.Pair
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Num 1) cv_limit)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_shift
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1))))))))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2)) (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Num 0)))))))
          (cv.Pair
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                    (cv.Pair
                      (cv_data_to_word_list_Seq
                        (cv.Pair
                          (cv_data_to_word_SilentFFI cv_c (cv.Num 3)
                            (cv.Pair (cv_fst (cv_data_to_word_adjust_sets cv_names))
                              (cv_insert (cv.Num 1) (cv.Num 0) (cv_snd (cv_data_to_word_adjust_sets cv_names)))))
                          (cv.Pair (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_sets cv_names)))
                            (cv.Pair (cv_data_to_word_SilentFFI cv_c (cv.Num 3) (cv_data_to_word_adjust_sets cv_names))
                              (cv.Num 0)))))
                      (cv.Num 0))))))
            (cv.Num 0)))))

/- HOL4: ∀cv.
    cv_data_to_word_GiveUp cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1)))))
         (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_sets (cv$Num 0))))) -/
def cv_data_to_word_GiveUp (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Pair (HOL.cv.Num 0) (cv_int_neg (HOL.cv.Num 1)))))
      (HOL.cv.Pair (HOL.cv.Num 12) (HOL.cv.Pair (HOL.cv.Num 1) (cv_data_to_word_adjust_sets (HOL.cv.Num 0)))))

/- HOL4: ∀cv_r.
    cv_data_to_word_BignumHalt cv_r =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 3)
         (cv$Pair cv_r
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Pair (cv$Num 0) (cv_data_to_word_GiveUp (cv$Num 0)))))) -/
def cv_data_to_word_BignumHalt (cv_r : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 3)
      (cv.Pair cv_r (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Num 0) (cv_data_to_word_GiveUp (cv.Num 0))))))

/- HOL4: ∀cv_c cv_n.
    cv_data_to_word_MakeBytes cv_c cv_n =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 3)
            (cv$Pair cv_n
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) cv_n) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair cv_n
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Pair (cv$Num 1) cv_n)
                           (cv$Pair
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) cv_n) (cv$Pair (cv$Num 0) (cv$Num 8)))))
                              (cv$Num 0)))))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair cv_n
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) cv_n)
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Pair (cv$Num 1) cv_n) (cv$Pair (cv$Num 0) (cv$Num 16))))) (cv$Num 0)))))))
               (cv$Pair
                  (cv_if
                     (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                        (cv$Num 32)) (cv$Num 0)
                     (cv$Pair (cv$Num 3)
                        (cv$Pair cv_n
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Pair (cv$Num 1) cv_n)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) cv_n) (cv$Pair (cv$Num 0) (cv$Num 32)))))
                                       (cv$Num 0)))))))) (cv$Num 0))))) -/
def cv_data_to_word_MakeBytes (cv_c : cv) (cv_n : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 3)
        (cv.Pair cv_n
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) cv_n) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair cv_n
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Pair (cv.Num 1) cv_n)
                  (cv.Pair
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_n) (cv.Pair (cv.Num 0) (cv.Num 8)))))
                    (cv.Num 0)))))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_n
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) cv_n)
                    (cv.Pair
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_n) (cv.Pair (cv.Num 0) (cv.Num 16)))))
                      (cv.Num 0)))))))
          (cv.Pair
            (cv_if
              (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv.Num 32))
              (cv.Num 0)
              (cv.Pair (cv.Num 3)
                (cv.Pair cv_n
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Pair (cv.Num 1) cv_n)
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_n) (cv.Pair (cv.Num 0) (cv.Num 32)))))
                          (cv.Num 0))))))))
            (cv.Num 0)))))

/- HOL4: ∀cv_c.
    cv_data_to_word_RefByte_code cv_c =
    (let
       cv0 =
         cv_min (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
           (cv_div
              (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (cv$Num 16));
       cv1 =
         cv$Pair (cv$Num 4)
           (cv$Pair (cv$Num 0)
              (cv$Pair
                 (cv$Pair (cv$Num 5)
                    (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Pair (cv$Num 0) (cv$Num 1)))))
                 (cv$Pair
                    (cv$Pair (cv$Num 0) (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv$Num 0))));
       cv2 =
         cv_data_to_word_SmallLsr cv1
           (cv_sub (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1));
       cv3 =
         cv$Pair (cv$Num 5)
           (cv$Pair (cv$Num 0)
              (cv$Pair cv1
                 (cv$Pair (cv$Num 0)
                    (cv_sub
                       (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                       (cv_data_to_word_recordtype.config.seldef.len_size cv_c)))))
     in
       cv$Pair (cv$Num 9)
         (cv$Pair (cv_data_to_word_BignumHalt (cv$Num 2))
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) cv2))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv_data_to_word_AllocVar cv_c cv0
                           (cv_fromList (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair cv1
                                             (cv$Pair (cv$Num 0)
                                                (cv_asm_arch_shift
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 7)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5)) (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 9) (cv$Pair (cv$Num 2) (cv$Num 0))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 4)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 9))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv_asm_arch_shift
                                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                    cv_c)))))) (cv$Num 0)))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Num 0)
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
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 5)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 9))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 6))
                                                                                                (cv$Num 0)))))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_sub
                                                                                          (cv_data_to_word_shift_length
                                                                                             cv_c)
                                                                                          (cv_asm_arch_shift
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c)))))))
                                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                              (cv$Num 0)))))))
                                                            (cv$Pair (cv$Num 9)
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 5)
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair cv3
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Num 7)) (cv$Num 0)))))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                                    (cv$Num 0)))))))
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv_data_to_word_MakeBytes cv_c (cv$Num 4))
                                                                        (cv$Pair (cv$Num 9)
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 6)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 9))
                                                                                    (cv$Num 5)))
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 11)
                                                                                          (cv$Pair (cv$Num 4)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
                                                                                                               (cv$Num 2))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 1)))))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv_int_add
                                                                                                            (cv_asm_arch_bytes
                                                                                                               (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                  cv_c))
                                                                                                            (cv_int_neg
                                                                                                               (cv$Num 1))))
                                                                                                      (cv$Num 0)))))))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 13)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 6)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Num 1))
                                                                                                      (cv$Num 13)))
                                                                                                (cv$Pair (cv$Num 9)
                                                                                                   (cv$Pair
                                                                                                      (cv_data_to_word_WriteLastBytes
                                                                                                         cv_c (cv$Num 1)
                                                                                                         (cv$Num 4)
                                                                                                         (cv$Num 11))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     7)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        4)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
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
                                                                                                                                    2))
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
                                                                                                                           11))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 9)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    4)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       7)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          3)
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))
                                                                                                                        (cv$Num
                                                                                                                           0))))))))))))))))))))))))))))))))))))))) -/
def cv_data_to_word_RefByte_code (cv_c : cv) : cv :=
  let cv0 :=
    cv_min (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
      (cv_div
        (cv_exp (cv.Num 2)
          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
        (cv.Num 16));
  let cv1 :=
    cv.Pair (cv.Num 4)
      (cv.Pair (cv.Num 0)
        (cv.Pair
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv.Num 0) (cv.Num 1)))))
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
            (cv.Num 0))));
  let cv2 :=
    cv_data_to_word_SmallLsr cv1
      (cv_sub (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv.Num 1));
  let cv3 :=
    cv.Pair (cv.Num 5)
      (cv.Pair (cv.Num 0)
        (cv.Pair cv1
          (cv.Pair (cv.Num 0)
            (cv_sub
              (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c)))));
  cv.Pair (cv.Num 9)
    (cv.Pair (cv_data_to_word_BignumHalt (cv.Num 2))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) cv2))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv_data_to_word_AllocVar cv_c cv0
                (cv_fromList (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair cv1
                            (cv.Pair (cv.Num 0)
                              (cv_asm_arch_shift
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 9) (cv.Pair (cv.Num 2) (cv.Num 0))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 9))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 5)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                                (cv.Pair (cv.Num 0)
                                                  (cv_asm_arch_shift
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c))))))
                                          (cv.Num 0)))))))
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
                                              (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 5)
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 4)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 9))
                                                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_sub (cv_data_to_word_shift_length cv_c)
                                                          (cv_asm_arch_shift
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                              cv_c)))))))
                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 5)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair cv3
                                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 7)) (cv.Num 0)))))
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 0)))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair (cv_data_to_word_MakeBytes cv_c (cv.Num 4))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 6)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 9)) (cv.Num 5)))
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 11)
                                                          (cv.Pair (cv.Num 4)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 5)
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                                                      (cv.Pair (cv.Num 0) (cv.Num 1)))))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv_int_add
                                                                      (cv_asm_arch_bytes
                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c))
                                                                      (cv_int_neg (cv.Num 1))))
                                                                  (cv.Num 0)))))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 3)
                                                            (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 6)
                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 13)))
                                                              (cv.Pair (cv.Num 9)
                                                                (cv.Pair
                                                                  (cv_data_to_word_WriteLastBytes cv_c (cv.Num 1)
                                                                    (cv.Num 4) (cv.Num 11))
                                                                  (cv.Pair (cv.Num 9)
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 3)
                                                                        (cv.Pair (cv.Num 7)
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7))
                                                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
                                                                                  (cv.Num 0)))))))
                                                                      (cv.Pair (cv.Num 8)
                                                                        (cv.Pair (cv.Num 0)
                                                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv.Pair (cv.Num 9)
                                                                                  (cv.Pair (cv.Num 4)
                                                                                    (cv.Pair (cv.Num 7)
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Num 0))))))
                                                                              (cv.Num
                                                                                0))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_conf cv_tag cv_len.
    cv_data_to_word_make_header cv_conf cv_tag cv_len =
    (let
       cv0 =
         cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
           (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)
     in
       cv_add (cv_add (cv_mul cv_len (cv_exp (cv$Num 2) cv0)) (cv_mul cv_tag (cv$Num 4))) (cv$Num 3)) -/
def cv_data_to_word_make_header (cv_conf : cv) (cv_tag : cv) (cv_len : cv) : cv :=
  let cv0 :=
    cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
      (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf);
  cv_add (cv_add (cv_mul cv_len (cv_exp (cv.Num 2) cv0)) (cv_mul cv_tag (cv.Num 4))) (cv.Num 3)

/- HOL4: ∀cv_c.
    cv_data_to_word_RefArray_code cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Pair (cv$Num 0) (cv$Num 1)))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0)
                           (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 2)) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 1))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 0)))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 1))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 3)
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
                                                                  (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                     cv_c)))))))
                                                (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_sub
                                                                     (cv_sub
                                                                        (cv_asm_arch_width_bits
                                                                           (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                              cv_c))
                                                                        (cv_data_to_word_recordtype.config.seldef.len_size
                                                                           cv_c)) (cv$Num 1))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_data_to_word_make_header cv_c (cv$Num 2) (cv$Num 0)))
                                                         (cv$Num 0)))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Num 5)))
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 11))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Num 0))))))
                                                         (cv$Num 0)))))))))))))))))) -/
def cv_data_to_word_RefArray_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv.Num 0) (cv.Num 1)))))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
                (cv.Pair (cv.Num 0)
                  (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 2)) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 1)) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 0)))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3)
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
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                          (cv.Pair (cv.Num 0)
                                            (cv_sub
                                              (cv_sub
                                                (cv_asm_arch_width_bits
                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
                                              (cv.Num 1))))))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0) (cv_data_to_word_make_header cv_c (cv.Num 2) (cv.Num 0)))
                                      (cv.Num 0)))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Num 5)))
                              (cv.Pair (cv.Num 8)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 11))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Num 0))))))
                                      (cv.Num 0))))))))))))))))))

/- HOL4: ∀cv_conf cv_r.
    cv_data_to_word_real_offset cv_conf cv_r =
    cv$Pair (cv$Num 4)
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Pair (cv$Num 0) (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf)))
            (cv$Pair
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Pair (cv$Num 1) cv_r)
                        (cv$Pair (cv$Num 0)
                           (cv_sub (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                              (cv$Num 1)))))) (cv$Num 0)))) -/
def cv_data_to_word_real_offset (cv_conf : cv) (cv_r : cv) : cv :=
  cv.Pair (cv.Num 4)
    (cv.Pair (cv.Num 0)
      (cv.Pair
        (cv.Pair (cv.Num 0)
          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf)))
        (cv.Pair
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Pair (cv.Num 1) cv_r)
                (cv.Pair (cv.Num 0)
                  (cv_sub (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                    (cv.Num 1))))))
          (cv.Num 0))))

/- HOL4: ∀cv_conf cv_r.
    cv_data_to_word_real_byte_offset cv_conf cv_r =
    cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) cv_r) (cv$Pair (cv$Num 0) (cv$Num 1)))) -/
def cv_data_to_word_real_byte_offset (cv_conf : cv) (cv_r : cv) : cv :=
  cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) cv_r) (cv.Pair (cv.Num 0) (cv.Num 1))))

/- HOL4: ∀cv_conf cv_r.
    cv_data_to_word_real_bit_offset cv_conf cv_r =
    cv$Pair (cv$Num 5) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) cv_r) (cv$Pair (cv$Num 0) (cv$Num 4)))) -/
def cv_data_to_word_real_bit_offset (cv_conf : cv) (cv_r : cv) : cv :=
  cv.Pair (cv.Num 5) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) cv_r) (cv.Pair (cv.Num 0) (cv.Num 4))))

/- HOL4: ∀cv_conf cv_r.
    cv_data_to_word_real_addr cv_conf cv_r =
    (let
       cv0 = cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf);
       cv1 = cv_data_to_word_shift_length cv_conf
     in
       cv_if
         (cv_if (cv_eq cv0 cv1)
            (cv_if (cv_eq (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf) (cv$Num 0))
               (cv_eq (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                  (cv$Pair
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 1) cv_r) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Num 0)))))
                     (cv$Num 0)))))
         (cv_if
            (cv_sub (cv$Num 1)
               (cv_lt (cv_add (cv_data_to_word_recordtype.config.seldef.pad_bits cv_conf) (cv$Num 1)) cv0))
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                     (cv$Pair
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) cv_r) (cv$Pair (cv$Num 0) (cv_sub cv1 cv0)))))
                        (cv$Num 0)))))
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6))
                     (cv$Pair
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) cv_r) (cv$Pair (cv$Num 0) cv1))))
                                 (cv$Pair (cv$Num 0) cv0)))) (cv$Num 0))))))) -/
def cv_data_to_word_real_addr (cv_conf : cv) (cv_r : cv) : cv :=
  let cv0 := cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf);
  let cv1 := cv_data_to_word_shift_length cv_conf;
  cv_if
    (cv_if (cv_eq cv0 cv1)
      (cv_if (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_conf) (cv.Num 0))
        (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf) (cv.Num 0)) (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 4)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
          (cv.Pair
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 1) cv_r) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))
            (cv.Num 0)))))
    (cv_if
      (cv_sub (cv.Num 1)
        (cv_lt (cv_add (backend_cv.cv_data_to_word_recordtype.config.seldef.pad_bits cv_conf) (cv.Num 1)) cv0))
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) cv_r) (cv.Pair (cv.Num 0) (cv_sub cv1 cv0)))))
              (cv.Num 0)))))
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6))
            (cv.Pair
              (cv.Pair (cv.Num 5)
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) cv_r) (cv.Pair (cv.Num 0) cv1))))
                    (cv.Pair (cv.Num 0) cv0))))
              (cv.Num 0))))))

/- HOL4: ∀cv_m cv_n.
    cv_data_to_word_all_ones cv_m cv_n =
    cv_if (cv_sub (cv$Num 1) (cv_lt cv_n cv_m)) (cv$Num 0) (cv_sub (cv_exp (cv$Num 2) cv_m) (cv_exp (cv$Num 2) cv_n)) -/
def cv_data_to_word_all_ones (cv_m : cv) (cv_n : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_lt cv_n cv_m)) (cv.Num 0) (cv_sub (cv_exp (cv.Num 2) cv_m) (cv_exp (cv.Num 2) cv_n))

/- HOL4: ∀cv_n cv_rep_len cv_k.
    cv_data_to_word_maxout_bits cv_n cv_rep_len cv_k =
    cv_if (cv_lt (cv_add (cv$Num 1) cv_n) (cv_exp (cv$Num 2) cv_rep_len)) (cv_mul cv_n (cv_exp (cv$Num 2) cv_k))
      (cv_data_to_word_all_ones (cv_add cv_k cv_rep_len) cv_k) -/
def cv_data_to_word_maxout_bits (cv_n : cv) (cv_rep_len : cv) (cv_k : cv) : cv :=
  cv_if (cv_lt (cv_add (cv.Num 1) cv_n) (cv_exp (cv.Num 2) cv_rep_len)) (cv_mul cv_n (cv_exp (cv.Num 2) cv_k))
    (cv_data_to_word_all_ones (cv_add cv_k cv_rep_len) cv_k)

/- HOL4: ∀cv_conf cv_tag cv_len.
    cv_data_to_word_ptr_bits cv_conf cv_tag cv_len =
    cv_int_bitwise_int_or
      (cv_data_to_word_maxout_bits cv_tag (cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf)
         (cv_add (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf)))
      (cv_data_to_word_maxout_bits cv_len (cv_data_to_word_recordtype.config.seldef.len_bits cv_conf) (cv$Num 1)) -/
def cv_data_to_word_ptr_bits (cv_conf : cv) (cv_tag : cv) (cv_len : cv) : cv :=
  cv_int_bitwise_int_or
    (cv_data_to_word_maxout_bits cv_tag (backend_cv.cv_data_to_word_recordtype.config.seldef.tag_bits cv_conf)
      (cv_add (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_conf)))
    (cv_data_to_word_maxout_bits cv_len (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_conf)
      (cv.Num 1))

/- HOL4: ∀cv_conf cv_tag cv_len.
    cv_data_to_word_encode_header cv_conf cv_tag cv_len =
    cv_if
      (cv_if
         (cv_lt cv_tag
            (cv_exp (cv$Num 2)
               (cv_sub
                  (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                     (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)) (cv$Num 2))))
         (cv_if
            (cv_lt cv_tag
               (cv_div
                  (cv_exp (cv$Num 2)
                     (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))) (cv$Num 16)))
            (cv_if
               (cv_lt cv_len
                  (cv_exp (cv$Num 2)
                     (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                        (cv$Num 4))))
               (cv_lt cv_len (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_conf))) (cv$Num 0))
            (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 1) (cv_data_to_word_make_header cv_conf cv_tag cv_len)) (cv$Num 0) -/
def cv_data_to_word_encode_header (cv_conf : cv) (cv_tag : cv) (cv_len : cv) : cv :=
  cv_if
    (cv_if
      (cv_lt cv_tag
        (cv_exp (cv.Num 2)
          (cv_sub
            (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
              (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf))
            (cv.Num 2))))
      (cv_if
        (cv_lt cv_tag
          (cv_div
            (cv_exp (cv.Num 2)
              (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf)))
            (cv.Num 16)))
        (cv_if
          (cv_lt cv_len
            (cv_exp (cv.Num 2)
              (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                (cv.Num 4))))
          (cv_lt cv_len (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf)))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 1) (cv_data_to_word_make_header cv_conf cv_tag cv_len)) (cv.Num 0)

/- HOL4: ∀cv_conf cv_cmp_by_contents cv_len.
    cv_data_to_word_make_byte_header cv_conf cv_cmp_by_contents cv_len =
    (let
       cv0 = cv_if cv_cmp_by_contents (cv$Num 7) (cv$Num 23)
     in
       cv_if (cv_eq (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf) (cv$Num 0))
         (cv_add
            (cv_mul (cv_add cv_len (cv$Num 4))
               (cv_exp (cv$Num 2)
                  (cv_sub (cv_sub (cv_asm_arch_width_bits (cv$Num 0)) (cv$Num 2))
                     (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)))) cv0)
         (cv_add
            (cv_mul (cv_add cv_len (cv$Num 8))
               (cv_exp (cv$Num 2)
                  (cv_sub
                     (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
                        (cv$Num 3)) (cv_data_to_word_recordtype.config.seldef.len_size cv_conf)))) cv0)) -/
def cv_data_to_word_make_byte_header (cv_conf : cv) (cv_cmp_by_contents : cv) (cv_len : cv) : cv :=
  let cv0 := cv_if cv_cmp_by_contents (cv.Num 7) (cv.Num 23);
  cv_if (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf) (cv.Num 0))
    (cv_add
      (cv_mul (cv_add cv_len (cv.Num 4))
        (cv_exp (cv.Num 2)
          (cv_sub (cv_sub (cv_asm_arch_width_bits (cv.Num 0)) (cv.Num 2))
            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf))))
      cv0)
    (cv_add
      (cv_mul (cv_add cv_len (cv.Num 8))
        (cv_exp (cv.Num 2)
          (cv_sub
            (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))
              (cv.Num 3))
            (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_conf))))
      cv0)

/- HOL4: ∀cv_conf cv_nf cv_tag cv_len.
    cv_data_to_word_make_ptr cv_conf cv_nf cv_tag cv_len =
    cv_int_bitwise_int_or
      (cv_int_mul cv_nf
         (cv_exp (cv$Num 2)
            (cv_sub (cv_data_to_word_shift_length cv_conf)
               (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_conf))))) (cv$Num 1) -/
def cv_data_to_word_make_ptr (cv_conf : cv) (cv_nf : cv) (cv_tag : cv) (cv_len : cv) : cv :=
  cv_int_bitwise_int_or
    (cv_int_mul cv_nf
      (cv_exp (cv.Num 2)
        (cv_sub (cv_data_to_word_shift_length cv_conf)
          (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_conf)))))
    (cv.Num 1)

/- HOL4: ∀cv_c cv_m cv_v cv_offset.
    cv_data_to_word_part_to_words cv_c cv_m cv_v cv_offset =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (let
            cv0 =
              cv_if (cv_eq (cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv$Num 0))
                (cv$Pair (cv_div (cv_snd cv_v) (cv$Num 4294967296))
                   (cv$Pair (cv_mod (cv_snd cv_v) (cv$Num 4294967296)) (cv$Num 0))) (cv$Pair (cv_snd cv_v) (cv$Num 0));
            cv1 = cv_data_to_word_encode_header cv_c (cv$Num 11) (cv_LENGTH cv0)
          in
            cv_if (cv_ispair cv1)
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_make_ptr cv_c cv_offset (cv$Num 0) (cv_LENGTH cv0)))
                    (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv1)) (cv_MAP_lam___F cv0)))) (cv$Num 0))
         (let
            cv0 = cv_MAP_o_n2w_ORD_explode (cv_mlstring_explode (cv_snd cv_v));
            cv1 = cv_LENGTH cv0;
            cv2 = cv_data_to_word_make_byte_header cv_c (cv$Num 1) cv1;
            cv3 =
              cv_if
                (cv_eq (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 32))
                (cv_add (cv_div cv1 (cv$Num 4)) (cv$Num 1)) (cv_add (cv_div cv1 (cv$Num 8)) (cv$Num 1));
            cv4 = cv_data_to_word_write_bytes cv_c cv0 (cv_REPLICATE cv3 (cv$Num 0))
          in
            cv_if
              (cv_if
                 (cv_lt cv3
                    (cv_exp (cv$Num 2)
                       (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv$Num 4))))
                 (cv_lt cv3 (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))) (cv$Num 0))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Pair (cv$Num 1) (cv_data_to_word_make_ptr cv_c cv_offset (cv$Num 0) cv3))
                    (cv$Pair (cv$Pair (cv$Num 0) cv2) (cv_MAP_lam___F cv4)))) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if
            (cv_if
               (cv_if
                  (cv_int_lt (cv_snd cv_v)
                     (cv_int_neg
                        (cv_div
                           (cv_exp (cv$Num 2)
                              (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                           (cv$Num 4)))) (cv$Num 0) (cv$Num 1))
               (cv_int_lt (cv_snd cv_v)
                  (cv_div
                     (cv_exp (cv$Num 2)
                        (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 4)))
               (cv$Num 0))
            (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_Smallnum (cv_snd cv_v))) (cv$Num 0)))
            (let
               cv0 =
                 cv_if (cv_eq (cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv$Num 0))
                   (let
                      cv0 = cv_multiword_i2mw (cv_snd cv_v)
                    in
                      cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_MAP_w2i (cv_snd cv0))) (cv$Num 0))
                   (let
                      cv0 = cv_multiword_i2mw' (cv_snd cv_v)
                    in
                      cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_MAP_w2i_1 (cv_snd cv0))) (cv$Num 0))
             in
               cv_if (cv_ispair cv0)
                 (let
                    cv1 =
                      cv_data_to_word_encode_header cv_c (cv_if (cv_fst cv0) (cv$Num 7) (cv$Num 3))
                        (cv_LENGTH (cv_snd cv0))
                  in
                    cv_if (cv_ispair cv1)
                      (cv$Pair (cv$Num 1)
                         (cv$Pair
                            (cv$Pair (cv$Num 1)
                               (cv_data_to_word_make_ptr cv_c cv_offset (cv$Num 0) (cv_LENGTH (cv_snd cv0))))
                            (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv1)) (cv_MAP_lam___F (cv_snd cv0))))) (cv$Num 0))
                 (cv$Num 0)))
         (cv_if (cv_ispair cv_v)
            (cv_if
               (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
                  (cv_sub (cv$Num 1) (cv_backend_common_is_exn_tag (cv_fst (cv_snd cv_v)))) (cv$Num 0))
               (cv_if
                  (cv_lt (cv_fst (cv_snd cv_v))
                     (cv_div
                        (cv_exp (cv$Num 2)
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                        (cv$Num 4)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv_mul (cv$Num 2) (cv_fst (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))
               (let
                  cv0 =
                    cv_data_to_word_encode_header cv_c (cv_mul (cv$Num 4) (cv_fst (cv_snd cv_v)))
                      (cv_LENGTH (cv_snd (cv_snd cv_v)))
                in
                  cv_if (cv_ispair cv0)
                    (cv$Pair (cv$Num 1)
                       (cv$Pair
                          (cv$Pair (cv$Num 1)
                             (cv_int_add
                                (cv_int_mul cv_offset
                                   (cv_exp (cv$Num 2)
                                      (cv_sub (cv_data_to_word_shift_length cv_c)
                                         (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
                                (cv_int_bitwise_int_or
                                   (cv_data_to_word_ptr_bits cv_c (cv_fst (cv_snd cv_v))
                                      (cv_LENGTH (cv_snd (cv_snd cv_v)))) (cv$Num 1))))
                          (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv0)) (cv_MAP_lookup_mem (cv_snd (cv_snd cv_v)) cv_m))))
                    (cv$Num 0))) (cv$Num 0))) -/
def cv_data_to_word_part_to_words (cv_c : cv) (cv_m : cv) (cv_v : cv) (cv_offset : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (let cv0 :=
        cv_if (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv.Num 0))
          (cv.Pair (cv_div (cv_snd cv_v) (cv.Num 4294967296))
            (cv.Pair (cv_mod (cv_snd cv_v) (cv.Num 4294967296)) (cv.Num 0)))
          (cv.Pair (cv_snd cv_v) (cv.Num 0));
      let cv1 := cv_data_to_word_encode_header cv_c (cv.Num 11) (cv_LENGTH cv0);
      cv_if (cv_ispair cv1)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_make_ptr cv_c cv_offset (cv.Num 0) (cv_LENGTH cv0)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv1)) (cv_MAP_lam___F cv0))))
        (cv.Num 0))
      (let cv0 := cv_MAP_o_n2w_ORD_explode (cv_mlstring_explode (cv_snd cv_v));
      let cv1 := cv_LENGTH cv0;
      let cv2 := cv_data_to_word_make_byte_header cv_c (cv.Num 1) cv1;
      let cv3 :=
        cv_if
          (cv_eq (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
            (cv.Num 32))
          (cv_add (cv_div cv1 (cv.Num 4)) (cv.Num 1)) (cv_add (cv_div cv1 (cv.Num 8)) (cv.Num 1));
      let cv4 := cv_data_to_word_write_bytes cv_c cv0 (cv_REPLICATE cv3 (cv.Num 0));
      cv_if
        (cv_if
          (cv_lt cv3
            (cv_exp (cv.Num 2)
              (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv.Num 4))))
          (cv_lt cv3 (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c)))
          (cv.Num 0))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 1) (cv_data_to_word_make_ptr cv_c cv_offset (cv.Num 0) cv3))
            (cv.Pair (cv.Pair (cv.Num 0) cv2) (cv_MAP_lam___F cv4))))
        (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if
        (cv_if
          (cv_if
            (cv_int_lt (cv_snd cv_v)
              (cv_int_neg
                (cv_div
                  (cv_exp (cv.Num 2)
                    (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                  (cv.Num 4))))
            (cv.Num 0) (cv.Num 1))
          (cv_int_lt (cv_snd cv_v)
            (cv_div
              (cv_exp (cv.Num 2)
                (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (cv.Num 4)))
          (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_Smallnum (cv_snd cv_v))) (cv.Num 0)))
        (let cv0 :=
          cv_if (cv_eq (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c) (cv.Num 0))
            (let cv0 := cv_multiword_i2mw (cv_snd cv_v);
            cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_MAP_w2i (cv_snd cv0))) (cv.Num 0))
            (let cv0 := cv_multiword_i2mw' (cv_snd cv_v);
            cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_MAP_w2i_1 (cv_snd cv0))) (cv.Num 0));
        cv_if (cv_ispair cv0)
          (let cv1 :=
            cv_data_to_word_encode_header cv_c (cv_if (cv_fst cv0) (cv.Num 7) (cv.Num 3)) (cv_LENGTH (cv_snd cv0));
          cv_if (cv_ispair cv1)
            (cv.Pair (cv.Num 1)
              (cv.Pair
                (cv.Pair (cv.Num 1) (cv_data_to_word_make_ptr cv_c cv_offset (cv.Num 0) (cv_LENGTH (cv_snd cv0))))
                (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv1)) (cv_MAP_lam___F (cv_snd cv0)))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_ispair cv_v)
        (cv_if
          (cv_if (cv_NULL (cv_snd (cv_snd cv_v)))
            (cv_sub (cv.Num 1) (cv_backend_common_is_exn_tag (cv_fst (cv_snd cv_v)))) (cv.Num 0))
          (cv_if
            (cv_lt (cv_fst (cv_snd cv_v))
              (cv_div
                (cv_exp (cv.Num 2)
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                (cv.Num 4)))
            (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_mul (cv.Num 2) (cv_fst (cv_snd cv_v)))) (cv.Num 0)))
            (cv.Num 0))
          (let cv0 :=
            cv_data_to_word_encode_header cv_c (cv_mul (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_LENGTH (cv_snd (cv_snd cv_v)));
          cv_if (cv_ispair cv0)
            (cv.Pair (cv.Num 1)
              (cv.Pair
                (cv.Pair (cv.Num 1)
                  (cv_int_add
                    (cv_int_mul cv_offset
                      (cv_exp (cv.Num 2)
                        (cv_sub (cv_data_to_word_shift_length cv_c)
                          (cv_asm_arch_shift (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
                    (cv_int_bitwise_int_or
                      (cv_data_to_word_ptr_bits cv_c (cv_fst (cv_snd cv_v)) (cv_LENGTH (cv_snd (cv_snd cv_v))))
                      (cv.Num 1))))
                (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv0)) (cv_MAP_lookup_mem (cv_snd (cv_snd cv_v)) cv_m))))
            (cv.Num 0)))
        (cv.Num 0)))

/- HOL4: ∀cv_v cv_off cv_m cv_i cv_c.
    cv_data_to_word_parts_to_words cv_c cv_m cv_i cv_v cv_off =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_data_to_word_part_to_words cv_c cv_m (cv_fst cv_v) cv_off
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (let
                 cv1 =
                   cv_data_to_word_parts_to_words cv_c (cv_insert cv_i (cv_fst (cv_snd cv0)) cv_m)
                     (cv_add cv_i (cv$Num 1)) (cv_snd cv_v)
                     (cv_int_add cv_off
                        (cv_mul (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                           (cv_LENGTH (cv_snd (cv_snd cv0)))))
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv$Pair (cv$Num 1)
                         (cv$Pair (cv_fst (cv_snd cv1)) (cv_APPEND (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))
                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 1) (cv$Pair (cv_data_to_word_lookup_mem cv_m (cv_sub cv_i (cv$Num 1))) (cv$Num 0))) -/
def cv_data_to_word_parts_to_words (cv_c : cv) (cv_m : cv) (cv_i : cv) (cv_v : cv) (cv_off : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_data_to_word_part_to_words cv_c cv_m (cv_fst cv_v) cv_off;
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_snd cv0))
        (let cv1 :=
          cv_data_to_word_parts_to_words cv_c (cv_insert cv_i (cv_fst (cv_snd cv0)) cv_m) (cv_add cv_i (cv.Num 1))
            (cv_snd cv_v)
            (cv_int_add cv_off
              (cv_mul (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (cv_LENGTH (cv_snd (cv_snd cv0)))));
        cv_if (cv_ispair cv1)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv1)) (cv_APPEND (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 1) (cv.Pair (cv_data_to_word_lookup_mem cv_m (cv_sub cv_i (cv.Num 1))) (cv.Num 0)))

/- HOL4: ∀cv.
    cv_data_to_word_Mul_code cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Num 8))))
         (cv$Pair (cv$Num 8)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0)))))
                     (cv$Num 0)))))) -/
def cv_data_to_word_Mul_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 8))))
      (HOL.cv.Pair (HOL.cv.Num 8)
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 12))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 0)))))
              (HOL.cv.Num 0))))))

/- HOL4: ∀cv.
    cv_data_to_word_Mod_code cv =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Num 12))))
         (cv$Pair (cv$Num 8)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                  (cv$Pair
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 6) (cv$Num 0)))))
                     (cv$Num 0)))))) -/
def cv_data_to_word_Mod_code (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 9)
    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 3) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 12))))
      (HOL.cv.Pair (HOL.cv.Num 8)
        (HOL.cv.Pair (HOL.cv.Num 0)
          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 12))
            (HOL.cv.Pair
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (HOL.cv.Num 2) (HOL.cv.Pair (HOL.cv.Num 4) (HOL.cv.Pair (HOL.cv.Num 6) (HOL.cv.Num 0)))))
              (HOL.cv.Num 0))))))

/- HOL4: ∀cv_v cv_c cv_a.
    cv_data_to_word_MemEqList cv_c cv_a cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3)) (cv$Pair (cv$Pair (cv$Num 0) cv_a) (cv$Num 0))))))))
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv_v))
                        (cv$Pair
                           (cv_data_to_word_MemEqList cv_c
                              (cv_int_add cv_a
                                 (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                              (cv_snd cv_v)) (cv$Num 0))))))))
      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 2)))) -/
def cv_data_to_word_MemEqList (cv_c : cv) (cv_a : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3)) (cv.Pair (cv.Pair (cv.Num 0) cv_a) (cv.Num 0))))))))
        (cv.Pair (cv.Num 10)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv_v))
                (cv.Pair
                  (cv_data_to_word_MemEqList cv_c
                    (cv_int_add cv_a
                      (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                    (cv_snd cv_v))
                  (cv.Num 0))))))))
    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 2))))

/- HOL4: ∀cv_c.
    cv_data_to_word_MemCopy_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
               (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair
                        (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 4)))))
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
                                                            (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                      (cv$Num 0)))))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 1)))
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
                                                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 24))
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 4)
                                                                     (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                                                            (cv$Num 0))))))))))))))))))) -/
def cv_data_to_word_MemCopy_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
          (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 4)))))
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
                          (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 1)))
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
                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 24))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                                        (cv.Num 0)))))))))))))))))))

/- HOL4: ∀cv_rep_len cv_k cv_dest cv_n.
    cv_data_to_word_Maxout_bits_code cv_rep_len cv_k cv_dest cv_n =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 1)
         (cv$Pair cv_n
            (cv$Pair (cv$Pair (cv$Num 1) (cv_sub (cv_exp (cv$Num 2) cv_rep_len) (cv$Num 1)))
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair cv_dest
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 1) cv_dest)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 1) cv_n) (cv$Pair (cv$Num 0) cv_k))))
                                    (cv$Num 0)))))))
                  (cv$Pair (cv$Num 3)
                     (cv$Pair cv_dest
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Pair (cv$Num 1) cv_dest)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_data_to_word_all_ones (cv_add cv_k cv_rep_len) cv_k))
                                    (cv$Num 0))))))))))) -/
def cv_data_to_word_Maxout_bits_code (cv_rep_len : cv) (cv_k : cv) (cv_dest : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 1)
      (cv.Pair cv_n
        (cv.Pair (cv.Pair (cv.Num 1) (cv_sub (cv_exp (cv.Num 2) cv_rep_len) (cv.Num 1)))
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair cv_dest
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Pair (cv.Num 1) cv_dest)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 1) cv_n) (cv.Pair (cv.Num 0) cv_k))))
                        (cv.Num 0)))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair cv_dest
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Pair (cv.Num 1) cv_dest)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_data_to_word_all_ones (cv_add cv_k cv_rep_len) cv_k))
                        (cv.Num 0)))))))))))

/- HOL4: ∀cv_c cv_tag cv_len cv_dest.
    cv_data_to_word_Make_ptr_bits_code cv_c cv_tag cv_len cv_dest =
    cv_data_to_word_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 3)
            (cv$Pair cv_dest
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 0))
                                             (cv$Pair (cv$Pair (cv$Num 2) (cv$Num 6)) (cv$Num 0)))))
                                    (cv$Pair (cv$Num 0)
                                       (cv_sub (cv_data_to_word_shift_length cv_c)
                                          (cv_asm_arch_shift (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                           (cv$Num 0)))))))
         (cv$Pair
            (cv_data_to_word_Maxout_bits_code (cv_data_to_word_recordtype.config.seldef.tag_bits cv_c)
               (cv_add (cv$Num 1) (cv_data_to_word_recordtype.config.seldef.len_bits cv_c)) cv_dest cv_tag)
            (cv$Pair
               (cv_data_to_word_Maxout_bits_code (cv_data_to_word_recordtype.config.seldef.len_bits cv_c) (cv$Num 1)
                  cv_dest cv_len) (cv$Num 0)))) -/
def cv_data_to_word_Make_ptr_bits_code (cv_c : cv) (cv_tag : cv) (cv_len : cv) (cv_dest : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 3)
        (cv.Pair cv_dest
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1))
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 0))
                              (cv.Pair (cv.Pair (cv.Num 2) (cv.Num 6)) (cv.Num 0)))))
                        (cv.Pair (cv.Num 0)
                          (cv_sub (cv_data_to_word_shift_length cv_c)
                            (cv_asm_arch_shift
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))))
                  (cv.Num 0)))))))
      (cv.Pair
        (cv_data_to_word_Maxout_bits_code (backend_cv.cv_data_to_word_recordtype.config.seldef.tag_bits cv_c)
          (cv_add (cv.Num 1) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_c)) cv_dest cv_tag)
        (cv.Pair
          (cv_data_to_word_Maxout_bits_code (backend_cv.cv_data_to_word_recordtype.config.seldef.len_bits cv_c)
            (cv.Num 1) cv_dest cv_len)
          (cv.Num 0))))

/- HOL4: ∀cv_c.
    cv_data_to_word_LongDiv_code cv_c =
    cv_if (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
      (cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv$Num 6))))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 28)) (cv$Pair (cv$Num 1) (cv$Num 3))))
                  (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))))))))
      (cv$Pair (cv$Num 9)
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 10) (cv$Pair (cv$Num 0) (cv$Num 0))))
            (cv$Pair (cv$Num 9)
               (cv$Pair
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv$Num 0)
                           (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 22))
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 11)
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 10) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Num 0))))))))
                              (cv$Num 0))))))))) -/
def cv_data_to_word_LongDiv_code (cv_c : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c)
    (cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 6))))))))
        (cv.Pair (cv.Num 9)
          (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 28)) (cv.Pair (cv.Num 1) (cv.Num 3))))
            (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
    (cv.Pair (cv.Num 9)
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 10) (cv.Pair (cv.Num 0) (cv.Num 0))))
        (cv.Pair (cv.Num 9)
          (cv.Pair
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 11)
                (cv.Pair (cv.Num 0)
                  (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))))
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 22))
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 11)
                        (cv.Pair (cv.Num 6)
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 10) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Num 0))))))))
                    (cv.Num 0)))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_LongDiv1_code cv_c =
    cv_if (cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c) (cv$Num 0)
      (cv$Pair (cv$Num 10)
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2))
                  (cv$Pair
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 28)) (cv$Pair (cv$Num 1) (cv$Num 10))))
                           (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 6)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair
                                          (cv_data_to_word_ShiftVar
                                             (cv_asm_arch_width_bits
                                                (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                             (cv$Num 6) (cv$Num 1))
                                          (cv$Pair
                                             (cv_data_to_word_ShiftVar
                                                (cv_asm_arch_width_bits
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (cv$Num 0) (cv$Num 4)
                                                (cv_sub
                                                   (cv_asm_arch_width_bits
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                   (cv$Num 1))) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 4)
                                       (cv_data_to_word_ShiftVar
                                          (cv_asm_arch_width_bits
                                             (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)) (cv$Num 1)
                                          (cv$Num 4) (cv$Num 1))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 8)
                                             (cv_data_to_word_ShiftVar
                                                (cv_asm_arch_width_bits
                                                   (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                (cv$Num 0) (cv$Num 8) (cv$Num 1))))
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
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Num 12)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 0)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 22))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair (cv$Num 8)
                                                                                             (cv$Pair (cv$Num 10)
                                                                                                (cv$Pair (cv$Num 12)
                                                                                                   (cv$Num 0))))))))
                                                                              (cv$Num 0))))) (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 10)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Num 12)
                                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 10)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 10)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0) (cv$Num 6))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 22))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 4)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 6)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     8)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        10)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           12)
                                                                                                                        (cv$Num
                                                                                                                           0))))))))
                                                                                                   (cv$Num 0)))))
                                                                                       (cv$Num 0)))))) (cv$Num 0))))))
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 8)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                                                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 1))
                                                                                 (cv$Num 0)))))))
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 16)
                                                                           (cv$Pair (cv$Num 4)
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv_int_neg (cv$Num 1)))
                                                                                       (cv$Num 0)))))))
                                                                     (cv$Pair (cv$Num 9)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 14)
                                                                                 (cv$Pair (cv$Num 4)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv_int_neg (cv$Num 1)))
                                                                                             (cv$Num 0)))))))
                                                                           (cv$Pair (cv$Num 9)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 0) (cv$Num 1))))
                                                                                 (cv$Pair (cv$Num 9)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair (cv$Num 5)
                                                                                                (cv$Pair (cv$Num 10)
                                                                                                   (cv$Pair (cv$Num 10)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 16)
                                                                                                         (cv$Num 1)))))))
                                                                                       (cv$Pair (cv$Num 9)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 12)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 12)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  14)
                                                                                                               (cv$Num 1)))))))
                                                                                             (cv$Pair (cv$Num 8)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Num 22))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 2)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     4)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        6)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           8)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 12)
                                                                                                                              (cv$Num
                                                                                                                                 0))))))))
                                                                                                         (cv$Num 0)))))))))))))))))))))))))))))))))) -/
def cv_data_to_word_LongDiv1_code (cv_c : cv) : cv :=
  cv_if (backend_cv.cv_data_to_word_recordtype.config.seldef.has_longdiv cv_c) (cv.Num 0)
    (cv.Pair (cv.Num 10)
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2))
            (cv.Pair
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 5) (cv.Pair (cv.Pair (cv.Num 17) (cv.Num 28)) (cv.Pair (cv.Num 1) (cv.Num 10))))
                  (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair
                            (cv_data_to_word_ShiftVar
                              (cv_asm_arch_width_bits
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                              (cv.Num 1) (cv.Num 6) (cv.Num 1))
                            (cv.Pair
                              (cv_data_to_word_ShiftVar
                                (cv_asm_arch_width_bits
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                (cv.Num 0) (cv.Num 4)
                                (cv_sub
                                  (cv_asm_arch_width_bits
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                  (cv.Num 1)))
                              (cv.Num 0)))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 4)
                          (cv_data_to_word_ShiftVar
                            (cv_asm_arch_width_bits
                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                            (cv.Num 1) (cv.Num 4) (cv.Num 1))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 8)
                              (cv_data_to_word_ShiftVar
                                (cv_asm_arch_width_bits
                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                (cv.Num 0) (cv.Num 8) (cv.Num 1))))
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
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Num 12)
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 22))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Num 6)
                                                            (cv.Pair (cv.Num 8)
                                                              (cv.Pair (cv.Num 10)
                                                                (cv.Pair (cv.Num 12) (cv.Num 0))))))))
                                                    (cv.Num 0)))))
                                            (cv.Num 0))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Num 12)
                                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 10)
                                                  (cv.Pair (cv.Num 1)
                                                    (cv.Pair (cv.Num 10)
                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 6))
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 8)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 22))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 4)
                                                                        (cv.Pair (cv.Num 6)
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair (cv.Num 10)
                                                                              (cv.Pair (cv.Num 12) (cv.Num 0))))))))
                                                                  (cv.Num 0)))))
                                                          (cv.Num 0))))))
                                                (cv.Num 0))))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 8)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Num 0)))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 3)
                                                (cv.Pair (cv.Num 16)
                                                  (cv.Pair (cv.Num 4)
                                                    (cv.Pair (cv.Num 4)
                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                                        (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1)))
                                                          (cv.Num 0)))))))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 14)
                                                      (cv.Pair (cv.Num 4)
                                                        (cv.Pair (cv.Num 4)
                                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                            (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1)))
                                                              (cv.Num 0)))))))
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 2)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Num 5)
                                                                (cv.Pair (cv.Num 10)
                                                                  (cv.Pair (cv.Num 10)
                                                                    (cv.Pair (cv.Num 16) (cv.Num 1)))))))
                                                          (cv.Pair (cv.Num 9)
                                                            (cv.Pair
                                                              (cv.Pair (cv.Num 2)
                                                                (cv.Pair (cv.Num 2)
                                                                  (cv.Pair (cv.Num 5)
                                                                    (cv.Pair (cv.Num 12)
                                                                      (cv.Pair (cv.Num 12)
                                                                        (cv.Pair (cv.Num 14) (cv.Num 1)))))))
                                                              (cv.Pair (cv.Num 8)
                                                                (cv.Pair (cv.Num 0)
                                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 22))
                                                                    (cv.Pair
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 2)
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 6)
                                                                              (cv.Pair (cv.Num 8)
                                                                                (cv.Pair (cv.Num 10)
                                                                                  (cv.Pair (cv.Num 12) (cv.Num 0))))))))
                                                                      (cv.Num 0))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_c cv_i cv_j.
    cv_data_to_word_LoadWord64 cv_c cv_i cv_j =
    cv$Pair (cv$Num 3)
      (cv$Pair cv_i
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 4)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_data_to_word_real_addr cv_c cv_j)
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))) (cv$Num 0))))))) -/
def cv_data_to_word_LoadWord64 (cv_c : cv) (cv_i : cv) (cv_j : cv) : cv :=
  cv.Pair (cv.Num 3)
    (cv.Pair cv_i
      (cv.Pair (cv.Num 3)
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_data_to_word_real_addr cv_c cv_j)
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                (cv.Num 0)))))))

/- HOL4: ∀cv_c cv_header cv_word1 cv_k.
    cv_data_to_word_LoadBignum cv_c cv_header cv_word1 cv_k =
    cv_data_to_word_list_Seq
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair cv_word1 (cv_data_to_word_real_addr cv_c cv_k)))
         (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair cv_header (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) cv_word1))))
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair cv_word1
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Pair (cv$Num 1) cv_word1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                    (cv$Num 0)))))))) (cv$Num 0)))) -/
def cv_data_to_word_LoadBignum (cv_c : cv) (cv_header : cv) (cv_word1 : cv) (cv_k : cv) : cv :=
  cv_data_to_word_list_Seq
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair cv_word1 (cv_data_to_word_real_addr cv_c cv_k)))
      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair cv_header (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) cv_word1))))
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair cv_word1
              (cv.Pair (cv.Num 3)
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Pair (cv.Num 1) cv_word1)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                        (cv.Num 0))))))))
          (cv.Num 0))))

/- HOL4: ∀cv_c.
    cv_data_to_word_InstallData_code cv_c =
    cv$Pair (cv$Num 10)
      (cv$Pair (cv$Num 3)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
               (cv$Pair
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 29))
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 6) (cv$Num 0)))) (cv$Num 0)))))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv_asm_arch_bytes
                                                         (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                   (cv$Num 0))))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_asm_arch_bytes
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair (cv$Pair (cv$Num 22) (cv$Pair (cv$Num 2) (cv$Num 4)))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv_asm_arch_bytes
                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                 cv_c))) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 4)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 3))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_mul (cv$Num 2)
                                                                                       (cv_asm_arch_bytes
                                                                                          (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                             cv_c)))) (cv$Num 0))))))))
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 31))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 6) (cv$Num 0)))))
                                                                        (cv$Num 0))))))))))))))))))))))) -/
def cv_data_to_word_InstallData_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 10)
    (cv.Pair (cv.Num 3)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
          (cv.Pair
            (cv.Pair (cv.Num 8)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 29))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Num 0)))) (cv.Num 0)))))
            (cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                (cv.Pair
                                  (cv.Pair (cv.Num 0)
                                    (cv_asm_arch_bytes
                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                  (cv.Num 0))))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 4)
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
                              (cv.Pair (cv.Pair (cv.Num 22) (cv.Pair (cv.Num 2) (cv.Num 4)))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 0)
                                                  (cv_asm_arch_bytes
                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                      cv_c)))
                                                (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 4)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 3))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_mul (cv.Num 2)
                                                          (cv_asm_arch_bytes
                                                            (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                              cv_c))))
                                                      (cv.Num 0))))))))
                                        (cv.Pair (cv.Num 8)
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 31))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 6) (cv.Num 0)))))
                                                (cv.Num 0)))))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_Install_code cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 15))))
         (cv$Pair (cv$Num 9)
            (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 2) (cv$Num 13))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 3)))
                                          (cv$Pair (cv$Num 0)
                                             (cv_sub
                                                (cv_sub
                                                   (cv_asm_arch_width_bits
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                                   (cv_asm_arch_shift
                                                      (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                                (cv_data_to_word_recordtype.config.seldef.len_size cv_c))))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 7))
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
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 1) (cv$Num 2))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv$Num 13)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 5))
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 7)) (cv$Num 0)))))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 21)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Num 7)
                                                                  (cv$Pair (cv$Num 5)
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair (cv$Num 2)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                              (cv$Num 0))))))))
                                                         (cv$Pair (cv$Num 15)
                                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0))))))))))))))))))))) -/
def cv_data_to_word_Install_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 15))))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 2) (cv.Num 13))))
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 3)))
                            (cv.Pair (cv.Num 0)
                              (cv_sub
                                (cv_sub
                                  (cv_asm_arch_width_bits
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                                  (cv_asm_arch_shift
                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 7)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7))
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
                          (cv.Pair (cv.Num 9)
                            (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 1) (cv.Num 2))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 13)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 5))
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 7)) (cv.Num 0)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 21)
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 7)
                                            (cv.Pair (cv.Num 5)
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Num 0))))))))
                                      (cv.Pair (cv.Num 15)
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))))))))))))))))))))

/- HOL4: ∀cv_conf cv_w.
    cv_data_to_word_get_lowerbits cv_conf cv_w =
    cv_int_bitwise_int_or (cv_int_mod cv_w (cv_exp (cv$Num 2) (cv_data_to_word_small_shift_length cv_conf))) (cv$Num 1) -/
def cv_data_to_word_get_lowerbits (cv_conf : cv) (cv_w : cv) : cv :=
  cv_int_bitwise_int_or (cv_int_mod cv_w (cv_exp (cv.Num 2) (cv_data_to_word_small_shift_length cv_conf))) (cv.Num 1)

/- HOL4: ∀cv_c.
    cv_data_to_word_FromList_code cv_c =
    (let
       cv0 =
         cv_min (cv_exp (cv$Num 2) (cv_data_to_word_recordtype.config.seldef.len_size cv_c))
           (cv_div
              (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
              (cv$Num 16));
       cv1 =
         cv$Pair (cv$Num 5)
           (cv$Pair (cv$Num 0)
              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                 (cv$Pair (cv$Num 0)
                    (cv_sub
                       (cv_sub (cv_asm_arch_width_bits (cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                          (cv_data_to_word_recordtype.config.seldef.len_size cv_c)) (cv$Num 1)))));
       cv2 =
         cv$Pair (cv$Num 9)
           (cv$Pair
              (cv$Pair (cv$Num 3)
                 (cv$Pair (cv$Num 6)
                    (cv$Pair (cv$Num 5)
                       (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Pair (cv$Num 0) (cv$Num 3)))))))
              (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 6) (cv$Num 0)))))
     in
       cv$Pair (cv$Num 9)
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 160))
                                       (cv$Pair cv2
                                          (cv$Pair (cv$Num 10)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 6)
                                                   (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 16)) (cv$Pair (cv$Num 0) cv2))))))))))
                           (cv$Num 0))))))
            (cv$Pair (cv$Num 9)
               (cv$Pair (cv_data_to_word_BignumHalt (cv$Num 2))
                  (cv$Pair (cv$Num 9)
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 2))))
                        (cv$Pair (cv$Num 9)
                           (cv$Pair
                              (cv_data_to_word_AllocVar cv_c cv0
                                 (cv_fromList (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Num 0))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 5)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair cv1
                                                         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 3))
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6)) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv$Num 5)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                                                               (cv$Pair (cv$Num 0) (cv$Num 1)))))))
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair (cv$Num 5)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                     (cv$Pair (cv$Num 0) (cv$Num 4)))))))
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair
                                                            (cv_data_to_word_Make_ptr_bits_code cv_c (cv$Num 9)
                                                               (cv$Num 7) (cv$Num 3))
                                                            (cv$Pair (cv$Num 8)
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair (cv$Num 4)
                                                                                 (cv$Pair (cv$Num 2)
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 5) (cv$Num 0)))))))
                                                                        (cv$Num 0))))))))))))))))))))))) -/
def cv_data_to_word_FromList_code (cv_c : cv) : cv :=
  let cv0 :=
    cv_min (cv_exp (cv.Num 2) (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
      (cv_div
        (cv_exp (cv.Num 2)
          (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
        (cv.Num 16));
  let cv1 :=
    cv.Pair (cv.Num 5)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
          (cv.Pair (cv.Num 0)
            (cv_sub
              (cv_sub (cv_asm_arch_width_bits (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c))
                (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size cv_c))
              (cv.Num 1)))));
  let cv2 :=
    cv.Pair (cv.Num 9)
      (cv.Pair
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Pair (cv.Num 0) (cv.Num 3)))))))
        (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 6) (cv.Num 0)))));
  cv.Pair (cv.Num 9)
    (cv.Pair
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 160))
                        (cv.Pair cv2
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 6)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16)) (cv.Pair (cv.Num 0) cv2))))))))))
                (cv.Num 0))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair (cv_data_to_word_BignumHalt (cv.Num 2))
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 2))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv_data_to_word_AllocVar cv_c cv0
                    (cv_fromList (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Num 0))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair cv1
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 3))
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Num 0))))))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv.Num 7)
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv.Num 5)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6)) (cv.Pair (cv.Num 0) (cv.Num 4)))))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv_data_to_word_Make_ptr_bits_code cv_c (cv.Num 9) (cv.Num 7) (cv.Num 3))
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 4)
                                                    (cv.Pair (cv.Num 2)
                                                      (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 5) (cv.Num 0)))))))
                                              (cv.Num 0))))))))))))))))))))))

/- HOL4: ∀cv_c.
    cv_data_to_word_FromList1_code cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Num 10)))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2))
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv_asm_arch_bytes (cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                                 (cv$Num 0)))))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                           (cv$Pair
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 2))))
                                    (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 8) (cv$Num 0))))))
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 10)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv_asm_arch_bytes
                                                                     (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                        cv_c))) (cv$Num 0))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 4)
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
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Num 4)
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 6))
                                                                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 2)) (cv$Num 0)))))))
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 8))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair (cv$Num 8)
                                                                                 (cv$Pair (cv$Num 10) (cv$Num 0)))))))
                                                                  (cv$Num 0))))))))))))))))))))) -/
def cv_data_to_word_FromList1_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Num 10)))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_asm_arch_bytes (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width cv_c)))
                      (cv.Num 0)))))))
          (cv.Pair (cv.Num 10)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                  (cv.Pair
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 2))))
                        (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 8) (cv.Num 0))))))
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Num 10)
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
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 4)
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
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
                                      (cv.Pair (cv.Num 6)
                                        (cv.Pair (cv.Num 4)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 6))
                                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 2)) (cv.Num 0)))))))
                                    (cv.Pair (cv.Num 8)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 4)
                                                  (cv.Pair (cv.Num 6)
                                                    (cv.Pair (cv.Num 8) (cv.Pair (cv.Num 10) (cv.Num 0)))))))
                                            (cv.Num 0)))))))))))))))))))))

/- HOL4: ∀cv_c cv_secn cv_l cv_ret cv_loc cv_v1.
    cv_data_to_word_force_thunk cv_c cv_secn cv_l cv_ret cv_loc cv_v1 =
    (let
       cv0 = cv_data_to_word_encode_header cv_c (cv$Num 14) (cv$Num 1)
     in
       cv_if (cv_ispair cv0)
         (cv$Pair
            (cv$Pair (cv$Num 10)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_data_to_word_adjust_var cv_v1)
                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                        (cv$Pair
                           (cv_if (cv_ispair cv_ret)
                              (cv_if (cv_ispair (cv_snd cv_ret))
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                                       (cv$Pair (cv$Num 1) (cv_data_to_word_adjust_var cv_v1)))) (cv$Num 0))
                              (cv$Pair (cv$Num 15)
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv_data_to_word_adjust_var cv_v1) (cv$Num 0)))))
                           (cv_data_to_word_list_Seq
                              (cv$Pair
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv$Num 1)
                                       (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 1)))
                                                   (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 60)) (cv$Num 0)))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 10)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 56))
                                                   (cv$Pair
                                                      (cv_if (cv_ispair cv_ret)
                                                         (cv_if (cv_ispair (cv_snd cv_ret))
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair
                                                                  (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv_asm_arch_bytes
                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c))) (cv$Num 0))))))))
                                                            (cv$Num 0))
                                                         (cv_data_to_word_list_Seq
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_asm_arch_bytes
                                                                                          (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                             cv_c))) (cv$Num 0))))))))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 15)
                                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))))
                                                                  (cv$Num 0)))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 4)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 24))
                                                                  (cv$Pair
                                                                     (cv_if (cv_ispair cv_ret)
                                                                        (cv_if (cv_ispair (cv_snd cv_ret))
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair
                                                                                 (cv_data_to_word_adjust_var
                                                                                    (cv_fst (cv_snd cv_ret)))
                                                                                 (cv$Pair (cv$Num 1)
                                                                                    (cv_data_to_word_adjust_var cv_v1))))
                                                                           (cv$Num 0))
                                                                        (cv$Pair (cv$Num 15)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair
                                                                                 (cv_data_to_word_adjust_var cv_v1)
                                                                                 (cv$Num 0)))))
                                                                     (cv_data_to_word_list_Seq
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 5)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 4)
                                                                                       (cv$Pair (cv$Num 0)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Num 1))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv_asm_arch_bytes
                                                                                                      (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                         cv_c)))
                                                                                                (cv$Num 0))))))))
                                                                           (cv$Pair
                                                                              (cv_if (cv_ispair cv_ret)
                                                                                 (cv_if (cv_ispair (cv_snd cv_ret))
                                                                                    (cv$Pair (cv$Num 8)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1)
                                                                                             (cv$Pair
                                                                                                (cv$Pair
                                                                                                   (cv_data_to_word_adjust_var
                                                                                                      (cv_fst
                                                                                                         (cv_snd cv_ret)))
                                                                                                   (cv$Num 0))
                                                                                                (cv$Pair
                                                                                                   (cv_data_to_word_adjust_sets
                                                                                                      (cv_snd
                                                                                                         (cv_snd cv_ret)))
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair cv_secn
                                                                                                         cv_l)))))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 1) cv_loc)
                                                                                             (cv$Pair
                                                                                                (cv$Pair
                                                                                                   (cv_data_to_word_adjust_var
                                                                                                      cv_v1)
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Num 0)))
                                                                                                (cv$Num 0)))))
                                                                                    (cv$Num 0))
                                                                                 (cv$Pair (cv$Num 8)
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 1) cv_loc)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair
                                                                                                   (cv_data_to_word_adjust_var
                                                                                                      cv_v1)
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Num 0))))
                                                                                             (cv$Num 0)))))) (cv$Num 0))))))))))))))
                                       (cv$Num 0)))))))))) (cv_add cv_l (cv$Num 1)))
         (cv$Pair (cv_data_to_word_GiveUp (cv$Num 0)) cv_l)) -/
def cv_data_to_word_force_thunk (cv_c : cv) (cv_secn : cv) (cv_l : cv) (cv_ret : cv) (cv_loc : cv) (cv_v1 : cv) : cv :=
  let cv0 := cv_data_to_word_encode_header cv_c (cv.Num 14) (cv.Num 1);
  cv_if (cv_ispair cv0)
    (cv.Pair
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_data_to_word_adjust_var cv_v1)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
              (cv.Pair
                (cv_if (cv_ispair cv_ret)
                  (cv_if (cv_ispair (cv_snd cv_ret))
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                        (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Num 0)))))
                (cv_data_to_word_list_Seq
                  (cv.Pair
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 1) (cv_data_to_word_real_addr cv_c (cv_data_to_word_adjust_var cv_v1))))
                    (cv.Pair
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 1)))
                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 60)) (cv.Num 0)))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 56))
                                (cv.Pair
                                  (cv_if (cv_ispair cv_ret)
                                    (cv_if (cv_ispair (cv_snd cv_ret))
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                                          (cv.Pair (cv.Num 3)
                                            (cv.Pair (cv.Num 4)
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv_asm_arch_bytes
                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                          cv_c)))
                                                    (cv.Num 0))))))))
                                      (cv.Num 0))
                                    (cv_data_to_word_list_Seq
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 4)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 0)
                                                        (cv_asm_arch_bytes
                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                            cv_c)))
                                                      (cv.Num 0))))))))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))))
                                          (cv.Num 0)))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair (cv.Num 4)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 24))
                                          (cv.Pair
                                            (cv_if (cv_ispair cv_ret)
                                              (cv_if (cv_ispair (cv_snd cv_ret))
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                                                    (cv.Pair (cv.Num 1) (cv_data_to_word_adjust_var cv_v1))))
                                                (cv.Num 0))
                                              (cv.Pair (cv.Num 15)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv_data_to_word_adjust_var cv_v1) (cv.Num 0)))))
                                            (cv_data_to_word_list_Seq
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
                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                    cv_c)))
                                                              (cv.Num 0))))))))
                                                (cv.Pair
                                                  (cv_if (cv_ispair cv_ret)
                                                    (cv_if (cv_ispair (cv_snd cv_ret))
                                                      (cv.Pair (cv.Num 8)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair
                                                              (cv.Pair
                                                                (cv_data_to_word_adjust_var (cv_fst (cv_snd cv_ret)))
                                                                (cv.Num 0))
                                                              (cv.Pair
                                                                (cv_data_to_word_adjust_sets (cv_snd (cv_snd cv_ret)))
                                                                (cv.Pair (cv.Num 0) (cv.Pair cv_secn cv_l)))))
                                                          (cv.Pair (cv.Pair (cv.Num 1) cv_loc)
                                                            (cv.Pair
                                                              (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                                (cv.Pair (cv.Num 5) (cv.Num 0)))
                                                              (cv.Num 0)))))
                                                      (cv.Num 0))
                                                    (cv.Pair (cv.Num 8)
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Pair (cv.Num 1) cv_loc)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv_data_to_word_adjust_var cv_v1)
                                                                (cv.Pair (cv.Num 5) (cv.Num 0))))
                                                            (cv.Num 0))))))
                                                  (cv.Num 0))))))))))))))
                        (cv.Num 0))))))))))
      (cv_add cv_l (cv.Num 1)))
    (cv.Pair (cv_data_to_word_GiveUp (cv.Num 0)) cv_l)

/- HOL4: ∀cv_c.
    cv_data_to_word_Equal_code cv_c =
    cv$Pair (cv$Num 9)
      (cv$Pair
         (cv$Pair (cv$Num 10)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                     (cv$Pair
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))))
                              (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))))) (cv$Num 0))))))
         (cv$Pair (cv$Num 9)
            (cv$Pair
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 2)) (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Num 0)))))))
               (cv$Pair (cv$Num 9)
                  (cv$Pair
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 10)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Num 1))))
                                                         (cv$Pair (cv$Num 15)
                                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                                   (cv$Pair (cv$Num 10)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4))
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 0))))
                                                                        (cv$Pair (cv$Num 15)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                                                  (cv$Pair (cv$Num 9)
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0) (cv$Num 2))))
                                                                        (cv$Pair (cv$Num 15)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 2) (cv$Num 0))))))))))))))))
                                    (cv$Num 0))))))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 3) (cv_data_to_word_real_addr cv_c (cv$Num 4)))))
                                                (cv$Pair (cv$Num 10)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 1)
                                                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 3)
                                                                        (cv$Pair (cv$Num 6)
                                                                           (cv$Pair (cv$Num 5)
                                                                              (cv$Pair (cv$Num 1)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 1) (cv$Num 1))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_sub
                                                                                          (cv_asm_arch_width_bits
                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c))
                                                                                          (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                             cv_c))))))))
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 6)
                                                                                                (cv$Pair (cv$Num 5)
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Num 2))
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Num 1)))))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 8)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 5)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     4)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        2)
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
                                                                                                                              (cv_data_to_word_tag_mask
                                                                                                                                 cv_c))
                                                                                                                           (cv$Num
                                                                                                                              0)))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv$Num
                                                                                                                     4)))))))
                                                                                                (cv$Pair (cv$Num 10)
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 6)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 0)
                                                                                                               (cv$Num 8))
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
                                                                                                                                 1))))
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
                                                                                                                                                0))))))))))))))))))))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0))))
                                                                                          (cv$Pair (cv$Num 15)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 0)))))))))))))
                                                               (cv$Pair (cv$Num 8)
                                                                  (cv$Pair (cv$Num 0)
                                                                     (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 19))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 4) (cv$Num 0))))
                                                                           (cv$Num 0)))))))))))) (cv$Num 0))))))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                             (cv$Pair
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 1)
                                                            (cv$Pair (cv$Num 3)
                                                               (cv_data_to_word_real_addr cv_c (cv$Num 2)))))
                                                      (cv$Pair (cv$Num 10)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 1)
                                                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 9)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv$Num 2)
                                                                                 (cv$Pair (cv$Num 0) (cv$Num 2))))
                                                                           (cv$Pair (cv$Num 15)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                                                     (cv$Pair (cv$Num 8)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 19))
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair (cv$Num 2)
                                                                                       (cv$Pair (cv$Num 4) (cv$Num 0))))
                                                                                 (cv$Num 0)))))))))))) (cv$Num 0))))))
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 20) (cv_data_to_word_real_addr cv_c (cv$Num 2))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 40) (cv_data_to_word_real_addr cv_c (cv$Num 4))))
                                             (cv$Pair (cv$Num 9)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 21)
                                                         (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 20)))))
                                                   (cv$Pair (cv$Num 9)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 41)
                                                               (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Num 40)))))
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 21)
                                                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 12))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 3)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair (cv$Num 5)
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Num 21))
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv_sub
                                                                                                         (cv_asm_arch_width_bits
                                                                                                            (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                               cv_c))
                                                                                                         (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                            cv_c))))))))
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 10)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 6)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 1)
                                                                                                         (cv$Num 0))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 0)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 9)
                                                                                                            (cv$Pair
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
                                                                                                                              2)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Num
                                                                                                                                    21))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv_int_bitwise_int_or
                                                                                                                                       (cv_data_to_word_tag_mask
                                                                                                                                          cv_c)
                                                                                                                                       (cv$Num
                                                                                                                                          2)))
                                                                                                                                 (cv$Num
                                                                                                                                    0)))))))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     9)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           10)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Num
                                                                                                                                       482))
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
                                                                                                                                                      1))))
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
                                                                                                                                    (cv$Num
                                                                                                                                       0))))))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           10)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              0)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       1)
                                                                                                                                    (cv$Num
                                                                                                                                       498))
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
                                                                                                                                                      1))))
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
                                                                                                                                    (cv$Num
                                                                                                                                       0)))))))))))))))
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 3)
                                                                                                   (cv$Pair (cv$Num 8)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 5)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 1)
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Num
                                                                                                                     41))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     0)
                                                                                                                  (cv_sub
                                                                                                                     (cv_asm_arch_width_bits
                                                                                                                        (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                           cv_c))
                                                                                                                     (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                                        cv_c))))))))
                                                                                                (cv$Pair (cv$Num 9)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 10)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 0)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  21)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        0)
                                                                                                                     (cv$Num
                                                                                                                        41))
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
                                                                                                                                    20)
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
                                                                                                                                                20))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv_asm_arch_bytes
                                                                                                                                                   (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                      cv_c)))
                                                                                                                                             (cv$Num
                                                                                                                                                0)))))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 9)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       3)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          40)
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
                                                                                                                                                      40))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv_asm_arch_bytes
                                                                                                                                                         (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                            cv_c)))
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)))))))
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
                                                                                                                                                20))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      6)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         20)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            40)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)))))
                                                                                                                                             (cv$Num
                                                                                                                                                0)))))))))
                                                                                                                     (cv$Num
                                                                                                                        0))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     23)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        5)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 4)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    2)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Num
                                                                                                                                          21))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv_data_to_word_tag_mask
                                                                                                                                             cv_c))
                                                                                                                                       (cv$Num
                                                                                                                                          0)))))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Num
                                                                                                                                 4)))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           43)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              5)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       4)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          2)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                1)
                                                                                                                                             (cv$Num
                                                                                                                                                41))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv_data_to_word_tag_mask
                                                                                                                                                   cv_c))
                                                                                                                                             (cv$Num
                                                                                                                                                0)))))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Num
                                                                                                                                       4)))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    23)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Num
                                                                                                                                          10))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             10)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   23)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         1)
                                                                                                                                                      (cv$Num
                                                                                                                                                         1))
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
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              9)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          23)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                43))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   10)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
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
                                                                                                                                                                              1))))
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
                                                                                                                                                                                             0))))))))))))))))
                                                                                                                                             (cv$Num
                                                                                                                                                0))))))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    9)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          10)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                6)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      1)
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))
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
                                                                                                                                                   (cv$Num
                                                                                                                                                      0))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          9)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      8)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            1)
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))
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
                                                                                                                                                         (cv$Num
                                                                                                                                                            0))))))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      23)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv$Num
                                                                                                                                                            43))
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
                                                                                                                                                                           1))))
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
                                                                                                                                                                     23)
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           0)
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           43))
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
                                                                                                                                                                                          0))))))))))))))))))))))))))))))))))))
                                                                              (cv$Num 0))))))
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 10)
                                                                        (cv$Pair (cv$Num 3)
                                                                           (cv$Pair (cv$Num 21)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 4))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 3)
                                                                                             (cv$Pair (cv$Num 2)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 2))))
                                                                                          (cv$Pair (cv$Num 15)
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 2)
                                                                                                   (cv$Num 0))))))
                                                                                    (cv$Num 0))))))
                                                                     (cv$Pair (cv$Num 9)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 10)
                                                                              (cv$Pair (cv$Num 3)
                                                                                 (cv$Pair (cv$Num 21)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1) (cv$Num 8))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 9)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 10)
                                                                                                   (cv$Pair (cv$Num 7)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 21)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 1)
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
                                                                                                               (cv$Num 0))))))
                                                                                                (cv$Pair (cv$Num 9)
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 3)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 6)
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 5)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     1)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Num
                                                                                                                           21))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           0)
                                                                                                                        (cv_sub
                                                                                                                           (cv_sub
                                                                                                                              (cv_asm_arch_width_bits
                                                                                                                                 (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                    cv_c))
                                                                                                                              (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                                                 cv_c))
                                                                                                                           (cv_asm_arch_shift
                                                                                                                              (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                 cv_c)))))))))
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     8)
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        5)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           1)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Num
                                                                                                                                 41))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv_sub
                                                                                                                                 (cv_sub
                                                                                                                                    (cv_asm_arch_width_bits
                                                                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                          cv_c))
                                                                                                                                    (cv_data_to_word_recordtype.config.seldef.len_size
                                                                                                                                       cv_c))
                                                                                                                                 (cv_asm_arch_shift
                                                                                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                       cv_c)))))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           10)
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              1)
                                                                                                                           (cv$Num
                                                                                                                              6))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 1)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    8)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Num
                                                                                                                                          6))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                10)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Num
                                                                                                                                                   8))))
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
                                                                                                                                       20)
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
                                                                                                                                                   20))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv_asm_arch_bytes
                                                                                                                                                      (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                         cv_c)))
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    9)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          3)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             40)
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
                                                                                                                                                         40))
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            0)
                                                                                                                                                         (cv_asm_arch_bytes
                                                                                                                                                            (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                               cv_c)))
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)))))))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          11)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv_list_insert
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   0)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      6)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         8)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            10)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               20)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  40)
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)))))))
                                                                                                                                             (cv$Num
                                                                                                                                                0))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   10)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         10)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv_asm_arch_bytes
                                                                                                                                                               (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                                  cv_c)))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  10)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)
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
                                                                                                                                                                                             1))))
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
                                                                                                                                                                                                            0))))))))))))))))
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  9)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        2)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Num
                                                                                                                                                                           3)
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              1)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 1)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    20)
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    0))))))
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        9)
                                                                                                                                                                     (cv$Pair
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              2)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Num
                                                                                                                                                                                 3)
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    1)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       3)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          40)
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          0))))))
                                                                                                                                                                        (cv$Pair
                                                                                                                                                                           (cv$Num
                                                                                                                                                                              9)
                                                                                                                                                                           (cv$Pair
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    10)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Num
                                                                                                                                                                                       0)
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          1)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                3))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                0)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   10)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      0)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         1)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               3))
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
                                                                                                                                                                                                                              1))))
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
                                                                                                                                                                                                                        1)
                                                                                                                                                                                                                     (cv$Pair
                                                                                                                                                                                                                        (cv$Pair
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              0)
                                                                                                                                                                                                                           (cv$Num
                                                                                                                                                                                                                              3))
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
                                                                                                                                                                                                                                             0)))))))))))))))))))))
                                                                                                                                                                              (cv$Pair
                                                                                                                                                                                 (cv$Num
                                                                                                                                                                                    9)
                                                                                                                                                                                 (cv$Pair
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          3)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Num
                                                                                                                                                                                             20)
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
                                                                                                                                                                                                         20))
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            0)
                                                                                                                                                                                                         (cv$Num
                                                                                                                                                                                                            1))
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         0)))))))
                                                                                                                                                                                    (cv$Pair
                                                                                                                                                                                       (cv$Num
                                                                                                                                                                                          9)
                                                                                                                                                                                       (cv$Pair
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                3)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   40)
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
                                                                                                                                                                                                               40))
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  0)
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  1))
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0)))))))
                                                                                                                                                                                          (cv$Pair
                                                                                                                                                                                             (cv$Num
                                                                                                                                                                                                3)
                                                                                                                                                                                             (cv$Pair
                                                                                                                                                                                                (cv$Num
                                                                                                                                                                                                   10)
                                                                                                                                                                                                (cv$Pair
                                                                                                                                                                                                   (cv$Num
                                                                                                                                                                                                      4)
                                                                                                                                                                                                   (cv$Pair
                                                                                                                                                                                                      (cv$Num
                                                                                                                                                                                                         1)
                                                                                                                                                                                                      (cv$Pair
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               1)
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               10))
                                                                                                                                                                                                         (cv$Pair
                                                                                                                                                                                                            (cv$Pair
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  0)
                                                                                                                                                                                                               (cv$Num
                                                                                                                                                                                                                  1))
                                                                                                                                                                                                            (cv$Num
                                                                                                                                                                                                               0))))))))))))))))))))))
                                                                                                                                             (cv_list_insert
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         6)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Num
                                                                                                                                                            8)
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               10)
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  20)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     40)
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     0)))))))
                                                                                                                                                (cv$Num
                                                                                                                                                   0)))))))))))))))))))
                                                                                          (cv$Num 0))))))
                                                                           (cv$Pair (cv$Num 9)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv$Num 1)
                                                                                       (cv$Pair (cv$Num 4)
                                                                                          (cv$Pair (cv$Num 2)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 21))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv_data_to_word_tag_mask
                                                                                                         cv_c))
                                                                                                   (cv$Num 0)))))))
                                                                                 (cv$Pair (cv$Num 9)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 10)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair (cv$Num 1)
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 1)
                                                                                                      (cv$Num 44))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 9)
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 3)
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
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Num
                                                                                                                                    20))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv_asm_arch_bytes
                                                                                                                                       (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                          cv_c)))
                                                                                                                                 (cv$Num
                                                                                                                                    0))))))))
                                                                                                            (cv$Pair
                                                                                                               (cv$Num 9)
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        3)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           3)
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
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Num
                                                                                                                                          40))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             0)
                                                                                                                                          (cv_asm_arch_bytes
                                                                                                                                             (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                                cv_c)))
                                                                                                                                       (cv$Num
                                                                                                                                          0))))))))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        9)
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              10)
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 0)
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    1)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Num
                                                                                                                                          3))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          0)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             10)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   1)
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         0)
                                                                                                                                                      (cv$Num
                                                                                                                                                         3))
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
                                                                                                                                                                        1))))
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
                                                                                                                                                                  1)
                                                                                                                                                               (cv$Pair
                                                                                                                                                                  (cv$Pair
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0)
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        3))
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
                                                                                                                                                                                       0)))))))))))))))))))))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              9)
                                                                                                                           (cv$Pair
                                                                                                                              (cv_if
                                                                                                                                 (cv_eq
                                                                                                                                    (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                       cv_c)
                                                                                                                                    (cv$Num
                                                                                                                                       0))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       9)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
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
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv$Num
                                                                                                                                                               20))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv_mul
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     2)
                                                                                                                                                                  (cv_asm_arch_bytes
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0))))
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))))))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             3)
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                3)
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
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               1)
                                                                                                                                                            (cv$Num
                                                                                                                                                               40))
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Pair
                                                                                                                                                               (cv$Num
                                                                                                                                                                  0)
                                                                                                                                                               (cv_mul
                                                                                                                                                                  (cv$Num
                                                                                                                                                                     2)
                                                                                                                                                                  (cv_asm_arch_bytes
                                                                                                                                                                     (cv$Num
                                                                                                                                                                        0))))
                                                                                                                                                            (cv$Num
                                                                                                                                                               0))))))))))
                                                                                                                                 (cv$Num
                                                                                                                                    0))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    10)
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       0)
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          1)
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                0)
                                                                                                                                             (cv$Num
                                                                                                                                                3))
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
                                                                                                                                                               1))))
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
                                                                                                                                                         1)
                                                                                                                                                      (cv$Pair
                                                                                                                                                         (cv$Pair
                                                                                                                                                            (cv$Num
                                                                                                                                                               0)
                                                                                                                                                            (cv$Num
                                                                                                                                                               3))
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
                                                                                                                                                                              0))))))))))))))))))))))))
                                                                                                      (cv$Num 0))))))
                                                                                       (cv$Pair (cv$Num 8)
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 1)
                                                                                                   (cv$Num 19))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 0)
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 2)
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 4)
                                                                                                            (cv$Num 0))))
                                                                                                   (cv$Num 0)))))))))))))))))))))))))))))))) -/
def cv_data_to_word_Equal_code (cv_c : cv) : cv :=
  cv.Pair (cv.Num 9)
    (cv.Pair
      (cv.Pair (cv.Num 10)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
              (cv.Pair
                (cv.Pair (cv.Num 9)
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))))
                    (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                (cv.Num 0))))))
      (cv.Pair (cv.Num 9)
        (cv.Pair
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2)) (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Num 0)))))))
          (cv.Pair (cv.Num 9)
            (cv.Pair
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
                                (cv.Pair
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 1))))
                                      (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                  (cv.Pair (cv.Num 10)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 2)
                                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                (cv.Pair (cv.Num 15)
                                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                            (cv.Pair (cv.Num 9)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                                                (cv.Pair (cv.Num 15)
                                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))))))))))))
                        (cv.Num 0))))))
              (cv.Pair (cv.Num 9)
                (cv.Pair
                  (cv.Pair (cv.Num 10)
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
                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 12))
                                        (cv.Pair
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
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 6)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 6)
                                                                (cv.Pair (cv.Num 5)
                                                                  (cv.Pair (cv.Num 1)
                                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 2))
                                                                      (cv.Pair (cv.Num 0) (cv.Num 1)))))))
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 8)
                                                                    (cv.Pair (cv.Num 5)
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 4)
                                                                            (cv.Pair (cv.Num 2)
                                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv_data_to_word_tag_mask cv_c))
                                                                                  (cv.Num 0)))))
                                                                          (cv.Pair (cv.Num 0) (cv.Num 4)))))))
                                                                (cv.Pair (cv.Num 10)
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 6)
                                                                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 9)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0) (cv.Num 1))))
                                                                              (cv.Pair (cv.Num 15)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                                                          (cv.Pair (cv.Num 10)
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 6)
                                                                                (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 8))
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
                                                                                              (cv.Num
                                                                                                0))))))))))))))))))))
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 0))))
                                                            (cv.Pair (cv.Num 15)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 2) (cv.Num 0)))))))))))))
                                          (cv.Pair (cv.Num 8)
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 0))))
                                                  (cv.Num 0))))))))))))
                            (cv.Num 0))))))
                  (cv.Pair (cv.Num 9)
                    (cv.Pair
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                              (cv.Pair
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 3)
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv.Num 3) (cv_data_to_word_real_addr cv_c (cv.Num 2)))))
                                    (cv.Pair (cv.Num 10)
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 12))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                                                  (cv.Pair (cv.Num 15)
                                                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                              (cv.Pair (cv.Num 8)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv.Num 0))))
                                                      (cv.Num 0))))))))))))
                                (cv.Num 0))))))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 20) (cv_data_to_word_real_addr cv_c (cv.Num 2))))
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 40) (cv_data_to_word_real_addr cv_c (cv.Num 4))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv.Num 21) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 20)))))
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 3)
                                        (cv.Pair (cv.Num 41) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Num 40)))))
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 10)
                                            (cv.Pair (cv.Num 3)
                                              (cv.Pair (cv.Num 21)
                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 12))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 3)
                                                          (cv.Pair (cv.Num 6)
                                                            (cv.Pair (cv.Num 5)
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv_sub
                                                                      (cv_asm_arch_width_bits
                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                          cv_c))
                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                        cv_c))))))))
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 10)
                                                              (cv.Pair (cv.Num 0)
                                                                (cv.Pair (cv.Num 6)
                                                                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                                                                    (cv.Pair (cv.Num 0)
                                                                      (cv.Pair (cv.Num 9)
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 3)
                                                                            (cv.Pair (cv.Num 1)
                                                                              (cv.Pair (cv.Num 4)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 1) (cv.Num 21))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv_int_bitwise_int_or
                                                                                          (cv_data_to_word_tag_mask
                                                                                            cv_c)
                                                                                          (cv.Num 2)))
                                                                                      (cv.Num 0)))))))
                                                                          (cv.Pair (cv.Num 9)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 10)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1) (cv.Num 482))
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 9)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Num 1))))
                                                                                            (cv.Pair (cv.Num 15)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 2)
                                                                                                  (cv.Num 0))))))
                                                                                        (cv.Num 0))))))
                                                                              (cv.Pair (cv.Num 10)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 1) (cv.Num 498))
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 9)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 2)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Num 1))))
                                                                                            (cv.Pair (cv.Num 15)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 2)
                                                                                                  (cv.Num 0))))))
                                                                                        (cv.Num 0)))))))))))))))
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 3)
                                                                  (cv.Pair (cv.Num 8)
                                                                    (cv.Pair (cv.Num 5)
                                                                      (cv.Pair (cv.Num 1)
                                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 41))
                                                                          (cv.Pair (cv.Num 0)
                                                                            (cv_sub
                                                                              (cv_asm_arch_width_bits
                                                                                (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                  cv_c))
                                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                                cv_c))))))))
                                                                (cv.Pair (cv.Num 9)
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 10)
                                                                      (cv.Pair (cv.Num 0)
                                                                        (cv.Pair (cv.Num 21)
                                                                          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 41))
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 9)
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 3)
                                                                                    (cv.Pair (cv.Num 20)
                                                                                      (cv.Pair (cv.Num 4)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Num 20))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv_asm_arch_bytes
                                                                                                  (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                    cv_c)))
                                                                                              (cv.Num 0)))))))
                                                                                  (cv.Pair (cv.Num 9)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 3)
                                                                                        (cv.Pair (cv.Num 40)
                                                                                          (cv.Pair (cv.Num 4)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Num 40))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv_asm_arch_bytes
                                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                        cv_c)))
                                                                                                  (cv.Num 0)))))))
                                                                                      (cv.Pair (cv.Num 8)
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Num 20))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 6)
                                                                                                  (cv.Pair (cv.Num 20)
                                                                                                    (cv.Pair (cv.Num 40)
                                                                                                      (cv.Num 0)))))
                                                                                              (cv.Num 0)))))))))
                                                                              (cv.Num 0))))))
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 23)
                                                                            (cv.Pair (cv.Num 5)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 4)
                                                                                    (cv.Pair (cv.Num 2)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 1) (cv.Num 21))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv_data_to_word_tag_mask
                                                                                              cv_c))
                                                                                          (cv.Num 0)))))
                                                                                  (cv.Pair (cv.Num 0) (cv.Num 4)))))))
                                                                        (cv.Pair (cv.Num 9)
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair (cv.Num 43)
                                                                                (cv.Pair (cv.Num 5)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 4)
                                                                                        (cv.Pair (cv.Num 2)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Num 41))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv_data_to_word_tag_mask
                                                                                                  cv_c))
                                                                                              (cv.Num 0)))))
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Num 4)))))))
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 10)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 23)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 1) (cv.Num 10))
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 10)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 23)
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Num 1))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 9)
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 3)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Num
                                                                                                                2))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 15)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Num
                                                                                                                0))))))
                                                                                                    (cv.Num 0)))))))))))
                                                                                (cv.Pair (cv.Num 9)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 10)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 23)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 43))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 10)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 6)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num 8))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 9)
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 3)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    1))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Num
                                                                                                                15)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    2)
                                                                                                                  (cv.Num
                                                                                                                    0))))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 10)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 1)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 6)
                                                                                                              (cv.Pair
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    8))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      9)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            2)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              0)
                                                                                                                            (cv.Num
                                                                                                                              0))))
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          15)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              2)
                                                                                                                            (cv.Num
                                                                                                                              0))))))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      9)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            2)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              0)
                                                                                                                            (cv.Num
                                                                                                                              2))))
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          15)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              2)
                                                                                                                            (cv.Num
                                                                                                                              0))))))))))))))))
                                                                                              (cv.Num 0))))))
                                                                                    (cv.Pair (cv.Num 9)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 10)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair (cv.Num 6)
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Num 0))
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 9)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 3)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 2)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Num
                                                                                                              0))))
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 15)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Num
                                                                                                              0))))))
                                                                                                  (cv.Num 0))))))
                                                                                        (cv.Pair (cv.Num 9)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 10)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 8)
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 1)
                                                                                                      (cv.Num 0))
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 9)
                                                                                                        (cv.Pair
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 3)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Num
                                                                                                                  2))))
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 15)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Num
                                                                                                                  0))))))
                                                                                                      (cv.Num 0))))))
                                                                                            (cv.Pair (cv.Num 10)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 23)
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv.Num 43))
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 9)
                                                                                                        (cv.Pair
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 3)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Num
                                                                                                                  1))))
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 15)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Num
                                                                                                                  0))))))
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 10)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 1)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 23)
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Num
                                                                                                                  43))
                                                                                                              (cv.Pair
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    9)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        3)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          2)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            0))))
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        15)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            2)
                                                                                                                          (cv.Num
                                                                                                                            0))))))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    9)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        3)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          2)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Num
                                                                                                                            2))))
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        15)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            2)
                                                                                                                          (cv.Num
                                                                                                                            0))))))))))))))))))))))))))))))))))))
                                                    (cv.Num 0))))))
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 10)
                                                (cv.Pair (cv.Num 3)
                                                  (cv.Pair (cv.Num 21)
                                                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 4))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 9)
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 3)
                                                              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Num 2))))
                                                            (cv.Pair (cv.Num 15)
                                                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                                        (cv.Num 0))))))
                                              (cv.Pair (cv.Num 9)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 10)
                                                    (cv.Pair (cv.Num 3)
                                                      (cv.Pair (cv.Num 21)
                                                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 8))
                                                          (cv.Pair
                                                            (cv.Pair (cv.Num 9)
                                                              (cv.Pair
                                                                (cv.Pair (cv.Num 10)
                                                                  (cv.Pair (cv.Num 7)
                                                                    (cv.Pair (cv.Num 21)
                                                                      (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 16))
                                                                        (cv.Pair
                                                                          (cv.Pair (cv.Num 9)
                                                                            (cv.Pair
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 2)
                                                                                  (cv.Pair (cv.Num 0) (cv.Num 2))))
                                                                              (cv.Pair (cv.Num 15)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair (cv.Num 2) (cv.Num 0))))))
                                                                          (cv.Num 0))))))
                                                                (cv.Pair (cv.Num 9)
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 3)
                                                                      (cv.Pair (cv.Num 6)
                                                                        (cv.Pair (cv.Num 5)
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                                                                              (cv.Pair (cv.Num 0)
                                                                                (cv_sub
                                                                                  (cv_sub
                                                                                    (cv_asm_arch_width_bits
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv_c))
                                                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                                      cv_c))
                                                                                  (cv_asm_arch_shift
                                                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                      cv_c)))))))))
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 8)
                                                                            (cv.Pair (cv.Num 5)
                                                                              (cv.Pair (cv.Num 1)
                                                                                (cv.Pair
                                                                                  (cv.Pair (cv.Num 1) (cv.Num 41))
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv_sub
                                                                                      (cv_sub
                                                                                        (cv_asm_arch_width_bits
                                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                            cv_c))
                                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.len_size
                                                                                          cv_c))
                                                                                      (cv_asm_arch_shift
                                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c)))))))))
                                                                        (cv.Pair (cv.Num 9)
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair (cv.Num 10)
                                                                                (cv.Pair (cv.Num 1) (cv.Num 6))))
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 10)
                                                                                  (cv.Pair (cv.Num 1)
                                                                                    (cv.Pair (cv.Num 8)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 0) (cv.Num 6))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 10)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Num 8))))
                                                                                          (cv.Num 0))))))
                                                                                (cv.Pair (cv.Num 9)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 3)
                                                                                      (cv.Pair (cv.Num 20)
                                                                                        (cv.Pair (cv.Num 4)
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Num 20))
                                                                                              (cv.Pair
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv_asm_arch_bytes
                                                                                                    (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                      cv_c)))
                                                                                                (cv.Num 0)))))))
                                                                                    (cv.Pair (cv.Num 9)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 3)
                                                                                          (cv.Pair (cv.Num 40)
                                                                                            (cv.Pair (cv.Num 4)
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Num 40))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv_asm_arch_bytes
                                                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                          cv_c)))
                                                                                                    (cv.Num 0)))))))
                                                                                        (cv.Pair (cv.Num 11)
                                                                                          (cv.Pair
                                                                                            (cv_list_insert
                                                                                              (cv.Pair (cv.Num 0)
                                                                                                (cv.Pair (cv.Num 6)
                                                                                                  (cv.Pair (cv.Num 8)
                                                                                                    (cv.Pair (cv.Num 10)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 20)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 40)
                                                                                                          (cv.Num
                                                                                                            0)))))))
                                                                                              (cv.Num 0))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 10)
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 10)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv_asm_arch_bytes
                                                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                            cv_c)))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 10)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 6)
                                                                                                              (cv.Pair
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    8))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      9)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            2)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              0)
                                                                                                                            (cv.Num
                                                                                                                              1))))
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          15)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            0)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              2)
                                                                                                                            (cv.Num
                                                                                                                              0))))))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      10)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        1)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          6)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              0)
                                                                                                                            (cv.Num
                                                                                                                              8))
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                9)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    3)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      2)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        0)
                                                                                                                                      (cv.Num
                                                                                                                                        0))))
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    15)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      0)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        2)
                                                                                                                                      (cv.Num
                                                                                                                                        0))))))
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                9)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    3)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      2)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        0)
                                                                                                                                      (cv.Num
                                                                                                                                        2))))
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    15)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      0)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        2)
                                                                                                                                      (cv.Num
                                                                                                                                        0))))))))))))))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 9)
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  3)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    1)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      1)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        20)
                                                                                                                      (cv.Num
                                                                                                                        0))))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 9)
                                                                                                              (cv.Pair
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    2)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      3)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        1)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          3)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            40)
                                                                                                                          (cv.Num
                                                                                                                            0))))))
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    9)
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        10)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            1)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                0)
                                                                                                                              (cv.Num
                                                                                                                                3))
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                0)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  10)
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    0)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      1)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          0)
                                                                                                                                        (cv.Num
                                                                                                                                          3))
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            9)
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                3)
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Num
                                                                                                                                                  2)
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    0)
                                                                                                                                                  (cv.Num
                                                                                                                                                    1))))
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                15)
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Num
                                                                                                                                                  0)
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    2)
                                                                                                                                                  (cv.Num
                                                                                                                                                    0))))))
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            10)
                                                                                                                                          (cv.Pair
                                                                                                                                            (cv.Num
                                                                                                                                              1)
                                                                                                                                            (cv.Pair
                                                                                                                                              (cv.Num
                                                                                                                                                1)
                                                                                                                                              (cv.Pair
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Num
                                                                                                                                                    0)
                                                                                                                                                  (cv.Num
                                                                                                                                                    3))
                                                                                                                                                (cv.Pair
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Num
                                                                                                                                                      9)
                                                                                                                                                    (cv.Pair
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          3)
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            2)
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              0)
                                                                                                                                                            (cv.Num
                                                                                                                                                              0))))
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          15)
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            0)
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              2)
                                                                                                                                                            (cv.Num
                                                                                                                                                              0))))))
                                                                                                                                                  (cv.Pair
                                                                                                                                                    (cv.Num
                                                                                                                                                      9)
                                                                                                                                                    (cv.Pair
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          3)
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            2)
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              0)
                                                                                                                                                            (cv.Num
                                                                                                                                                              2))))
                                                                                                                                                      (cv.Pair
                                                                                                                                                        (cv.Num
                                                                                                                                                          15)
                                                                                                                                                        (cv.Pair
                                                                                                                                                          (cv.Num
                                                                                                                                                            0)
                                                                                                                                                          (cv.Pair
                                                                                                                                                            (cv.Num
                                                                                                                                                              2)
                                                                                                                                                            (cv.Num
                                                                                                                                                              0)))))))))))))))))))))
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        9)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            3)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Num
                                                                                                                              20)
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                4)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  0)
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      1)
                                                                                                                                    (cv.Num
                                                                                                                                      20))
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Num
                                                                                                                                        0)
                                                                                                                                      (cv.Num
                                                                                                                                        1))
                                                                                                                                    (cv.Num
                                                                                                                                      0)))))))
                                                                                                                        (cv.Pair
                                                                                                                          (cv.Num
                                                                                                                            9)
                                                                                                                          (cv.Pair
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                3)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  40)
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    4)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      0)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          1)
                                                                                                                                        (cv.Num
                                                                                                                                          40))
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            0)
                                                                                                                                          (cv.Num
                                                                                                                                            1))
                                                                                                                                        (cv.Num
                                                                                                                                          0)))))))
                                                                                                                            (cv.Pair
                                                                                                                              (cv.Num
                                                                                                                                3)
                                                                                                                              (cv.Pair
                                                                                                                                (cv.Num
                                                                                                                                  10)
                                                                                                                                (cv.Pair
                                                                                                                                  (cv.Num
                                                                                                                                    4)
                                                                                                                                  (cv.Pair
                                                                                                                                    (cv.Num
                                                                                                                                      1)
                                                                                                                                    (cv.Pair
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Num
                                                                                                                                          1)
                                                                                                                                        (cv.Num
                                                                                                                                          10))
                                                                                                                                      (cv.Pair
                                                                                                                                        (cv.Pair
                                                                                                                                          (cv.Num
                                                                                                                                            0)
                                                                                                                                          (cv.Num
                                                                                                                                            1))
                                                                                                                                        (cv.Num
                                                                                                                                          0))))))))))))))))))))))
                                                                                              (cv_list_insert
                                                                                                (cv.Pair (cv.Num 0)
                                                                                                  (cv.Pair (cv.Num 6)
                                                                                                    (cv.Pair (cv.Num 8)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 10)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 20)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 40)
                                                                                                            (cv.Num
                                                                                                              0)))))))
                                                                                                (cv.Num
                                                                                                  0)))))))))))))))))))
                                                            (cv.Num 0))))))
                                                  (cv.Pair (cv.Num 9)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv.Num 1)
                                                          (cv.Pair (cv.Num 4)
                                                            (cv.Pair (cv.Num 2)
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 21))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 0) (cv_data_to_word_tag_mask cv_c))
                                                                  (cv.Num 0)))))))
                                                      (cv.Pair (cv.Num 9)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 10)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Num 1)
                                                                (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 44))
                                                                  (cv.Pair
                                                                    (cv.Pair (cv.Num 9)
                                                                      (cv.Pair
                                                                        (cv.Pair (cv.Num 3)
                                                                          (cv.Pair (cv.Num 1)
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair (cv.Num 4)
                                                                                (cv.Pair (cv.Num 0)
                                                                                  (cv.Pair
                                                                                    (cv.Pair (cv.Num 1) (cv.Num 20))
                                                                                    (cv.Pair
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv_asm_arch_bytes
                                                                                          (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                            cv_c)))
                                                                                      (cv.Num 0))))))))
                                                                        (cv.Pair (cv.Num 9)
                                                                          (cv.Pair
                                                                            (cv.Pair (cv.Num 3)
                                                                              (cv.Pair (cv.Num 3)
                                                                                (cv.Pair (cv.Num 3)
                                                                                  (cv.Pair (cv.Num 4)
                                                                                    (cv.Pair (cv.Num 0)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 1) (cv.Num 40))
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 0)
                                                                                            (cv_asm_arch_bytes
                                                                                              (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                cv_c)))
                                                                                          (cv.Num 0))))))))
                                                                            (cv.Pair (cv.Num 9)
                                                                              (cv.Pair
                                                                                (cv.Pair (cv.Num 10)
                                                                                  (cv.Pair (cv.Num 0)
                                                                                    (cv.Pair (cv.Num 1)
                                                                                      (cv.Pair
                                                                                        (cv.Pair (cv.Num 0) (cv.Num 3))
                                                                                        (cv.Pair (cv.Num 0)
                                                                                          (cv.Pair (cv.Num 10)
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Pair (cv.Num 1)
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Num 3))
                                                                                                  (cv.Pair
                                                                                                    (cv.Pair (cv.Num 9)
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 3)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 2)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Num
                                                                                                                1))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 15)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 0)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 2)
                                                                                                              (cv.Num
                                                                                                                0))))))
                                                                                                    (cv.Pair (cv.Num 10)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 1)
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 0)
                                                                                                              (cv.Num
                                                                                                                3))
                                                                                                            (cv.Pair
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  9)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      3)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        2)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Num
                                                                                                                          0))))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      15)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        0)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          2)
                                                                                                                        (cv.Num
                                                                                                                          0))))))
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  9)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      3)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        2)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          0)
                                                                                                                        (cv.Num
                                                                                                                          2))))
                                                                                                                  (cv.Pair
                                                                                                                    (cv.Num
                                                                                                                      15)
                                                                                                                    (cv.Pair
                                                                                                                      (cv.Num
                                                                                                                        0)
                                                                                                                      (cv.Pair
                                                                                                                        (cv.Num
                                                                                                                          2)
                                                                                                                        (cv.Num
                                                                                                                          0)))))))))))))))))))))
                                                                                (cv.Pair (cv.Num 9)
                                                                                  (cv.Pair
                                                                                    (cv_if
                                                                                      (cv_eq
                                                                                        (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                          cv_c)
                                                                                        (cv.Num 0))
                                                                                      (cv.Pair (cv.Num 9)
                                                                                        (cv.Pair
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 1)
                                                                                              (cv.Pair (cv.Num 3)
                                                                                                (cv.Pair (cv.Num 4)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv.Num 20))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv_mul
                                                                                                            (cv.Num 2)
                                                                                                            (cv_asm_arch_bytes
                                                                                                              (cv.Num
                                                                                                                0))))
                                                                                                        (cv.Num
                                                                                                          0))))))))
                                                                                          (cv.Pair (cv.Num 3)
                                                                                            (cv.Pair (cv.Num 3)
                                                                                              (cv.Pair (cv.Num 3)
                                                                                                (cv.Pair (cv.Num 4)
                                                                                                  (cv.Pair (cv.Num 0)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 1)
                                                                                                        (cv.Num 40))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 0)
                                                                                                          (cv_mul
                                                                                                            (cv.Num 2)
                                                                                                            (cv_asm_arch_bytes
                                                                                                              (cv.Num
                                                                                                                0))))
                                                                                                        (cv.Num
                                                                                                          0))))))))))
                                                                                      (cv.Num 0))
                                                                                    (cv.Pair (cv.Num 10)
                                                                                      (cv.Pair (cv.Num 0)
                                                                                        (cv.Pair (cv.Num 1)
                                                                                          (cv.Pair
                                                                                            (cv.Pair (cv.Num 0)
                                                                                              (cv.Num 3))
                                                                                            (cv.Pair
                                                                                              (cv.Pair (cv.Num 9)
                                                                                                (cv.Pair
                                                                                                  (cv.Pair (cv.Num 3)
                                                                                                    (cv.Pair (cv.Num 2)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num 1))))
                                                                                                  (cv.Pair (cv.Num 15)
                                                                                                    (cv.Pair (cv.Num 0)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 2)
                                                                                                        (cv.Num 0))))))
                                                                                              (cv.Pair (cv.Num 10)
                                                                                                (cv.Pair (cv.Num 1)
                                                                                                  (cv.Pair (cv.Num 1)
                                                                                                    (cv.Pair
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 0)
                                                                                                        (cv.Num 3))
                                                                                                      (cv.Pair
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 9)
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 3)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    0))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Num
                                                                                                                15)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    2)
                                                                                                                  (cv.Num
                                                                                                                    0))))))
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 9)
                                                                                                          (cv.Pair
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 3)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  2)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    0)
                                                                                                                  (cv.Num
                                                                                                                    2))))
                                                                                                            (cv.Pair
                                                                                                              (cv.Num
                                                                                                                15)
                                                                                                              (cv.Pair
                                                                                                                (cv.Num
                                                                                                                  0)
                                                                                                                (cv.Pair
                                                                                                                  (cv.Num
                                                                                                                    2)
                                                                                                                  (cv.Num
                                                                                                                    0))))))))))))))))))))))))
                                                                    (cv.Num 0))))))
                                                          (cv.Pair (cv.Num 8)
                                                            (cv.Pair (cv.Num 0)
                                                              (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 19))
                                                                (cv.Pair
                                                                  (cv.Pair (cv.Num 0)
                                                                    (cv.Pair (cv.Num 2)
                                                                      (cv.Pair (cv.Num 4) (cv.Num 0))))
                                                                  (cv.Num 0))))))))))))))))))))))))))))))))

end backend_word_cv
