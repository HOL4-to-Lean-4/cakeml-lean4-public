import CakeML.CvTranslator.Generated.BackendCv4
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.CvTranslator.CvStd
import CakeML.CvTranslator.ToDataCv
import CakeML.Semantics.Ast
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


/- HOL4: ∀cv_x_v cv_x_r cv_y_y_v2 cv_y_v.
    cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_x_v cv_x_r cv_y_y_v2 cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair cv0 (cv$Pair cv_y_v cv_y_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v cv_y_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 (cv_x_v : cv) (cv_x_r : cv) (cv_y_y_v2 : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair cv0 (cv.Pair cv_y_v cv_y_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v cv_y_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_kf cv_y_v0 cv_y_v2.
    cv_wRegWrite2_lam_wRegWrite1_lam_ cv_x_v cv_x_r cv_y_kf cv_y_v0 cv_y_v2 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v)) (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_y_kf cv_y_v0 cv_y_v2 cv0)
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_y_kf cv_y_v0 cv_y_v2 (cv_add (cv_fst cv_x_v) (cv$Num 1)))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_add (cv_fst cv_x_v) (cv$Num 1))
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite2_lam_wRegWrite1_lam_ (cv_x_v : cv) (cv_x_r : cv) (cv_y_kf : cv) (cv_y_v0 : cv) (cv_y_v2 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v)) (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_y_kf cv_y_v0 cv_y_v2 cv0)
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_y_kf cv_y_v0 cv_y_v2 (cv_add (cv_fst cv_x_v) (cv.Num 1)))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_add (cv_fst cv_x_v) (cv.Num 1))
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Mem_Load_A cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Mem_Load_A (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Mem_Load8_ cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Mem_Load8_ (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Mem_Load32 cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Mem_Load32 (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2.
    cv_wRegWrite1_lam_Inst_FP_FPMovTo cv_x_v cv_x_r cv_y_v2 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair cv0 (cv$Pair (cv$Num 0) cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 12) (cv$Pair (cv_fst cv_x_v) (cv$Pair (cv$Num 0) cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_FP_FPMovTo (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair cv0 (cv.Pair (cv.Num 0) cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 12) (cv.Pair (cv_fst cv_x_v) (cv.Pair (cv.Num 0) cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_FP_FPLessE cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_FP_FPLessE (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_FP_FPLess cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_FP_FPLess (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_FP_FPEqual cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_FP_FPEqual (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v1.
    cv_wRegWrite1_lam_Inst_Const cv_x_v cv_x_r cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v)) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair cv0 cv_y_v1)))
              (cv$Pair (cv$Num 6)
                 (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) cv_y_v1)))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Const (cv_x_v : cv) (cv_x_r : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v)) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair cv0 cv_y_v1)))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) cv_y_v1)))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Arith_SubO cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 7) (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 7) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_SubO (cv_x_v : cv) (cv_x_r : cv) (cv_y_v3 : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 7) (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 7) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v1 cv_y_v2 cv_y_v0.
    cv_wRegWrite1_lam_Inst_Arith_Shif cv_x_v cv_x_r cv_y_v1 cv_y_v2 cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2)
                    (cv$Pair (cv$Num 1) (cv$Pair cv_y_v0 (cv$Pair cv0 (cv$Pair cv_y_v2 (cv$Pair (cv$Num 0) cv_y_v1)))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair cv_y_v0 (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 (cv$Pair (cv$Num 0) cv_y_v1)))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_Shif (cv_x_v : cv) (cv_x_r : cv) (cv_y_v1 : cv) (cv_y_v2 : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 1) (cv.Pair cv_y_v0 (cv.Pair cv0 (cv.Pair cv_y_v2 (cv.Pair (cv.Num 0) cv_y_v1)))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_y_v0 (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 (cv.Pair (cv.Num 0) cv_y_v1)))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1 cv_y_v0.
    cv_wRegWrite1_lam_Inst_Arith_Shif_2 cv_x_v cv_x_r cv_y_v2 cv_y_v1 cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2)
                    (cv$Pair (cv$Num 1) (cv$Pair cv_y_v0 (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair (cv$Num 1) cv_y_v2)))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair cv_y_v0 (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair (cv$Num 1) cv_y_v2)))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_Shif_2 (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 1) (cv.Pair cv_y_v0 (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair (cv.Num 1) cv_y_v2)))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_y_v0 (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair (cv.Num 1) cv_y_v2)))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Arith_IMul cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 8) (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 8) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_IMul (cv_x_v : cv) (cv_x_r : cv) (cv_y_v3 : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 8) (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 8) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Arith_Div cv_x_v cv_x_r cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair cv0 (cv$Pair cv_y_v1 cv_y_v2)))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 cv_y_v2)))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_Div (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair cv0 (cv.Pair cv_y_v1 cv_y_v2)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 cv_y_v2)))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v1 cv_y_v2 cv_y_v0.
    cv_wRegWrite1_lam_Inst_Arith_Bino cv_x_v cv_x_r cv_y_v1 cv_y_v2 cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2)
                    (cv$Pair (cv$Num 0) (cv$Pair cv_y_v0 (cv$Pair cv0 (cv$Pair cv_y_v2 (cv$Pair (cv$Num 0) cv_y_v1)))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 0)
                             (cv$Pair cv_y_v0 (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 (cv$Pair (cv$Num 0) cv_y_v1)))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_Bino (cv_x_v : cv) (cv_x_r : cv) (cv_y_v1 : cv) (cv_y_v2 : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0) (cv.Pair cv_y_v0 (cv.Pair cv0 (cv.Pair cv_y_v2 (cv.Pair (cv.Num 0) cv_y_v1)))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 0)
                  (cv.Pair cv_y_v0 (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 (cv.Pair (cv.Num 0) cv_y_v1)))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v2 cv_y_v1 cv_y_v0.
    cv_wRegWrite1_lam_Inst_Arith_Bino_2 cv_x_v cv_x_r cv_y_v2 cv_y_v1 cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2)
                    (cv$Pair (cv$Num 0) (cv$Pair cv_y_v0 (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair (cv$Num 1) cv_y_v2)))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 0)
                             (cv$Pair cv_y_v0 (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair (cv$Num 1) cv_y_v2)))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_Bino_2 (cv_x_v : cv) (cv_x_r : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0) (cv.Pair cv_y_v0 (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair (cv.Num 1) cv_y_v2)))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 0)
                  (cv.Pair cv_y_v0 (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair (cv.Num 1) cv_y_v2)))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Arith_AddO cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 6) (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 6) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_AddO (cv_x_v : cv) (cv_x_r : cv) (cv_y_v3 : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 6) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1.
    cv_wRegWrite1_lam_Inst_Arith_AddC cv_x_v cv_x_r cv_y_v3 cv_y_v2 cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_snd cv_x_v))
         (let
            cv0 = cv_div cv_x_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_x_v))
              (cv$Pair (cv$Num 1)
                 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 5) (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 5) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Pair cv_y_v2 cv_y_v3))))))
                    (cv$Pair (cv$Num 25)
                       (cv$Pair (cv_fst cv_x_v)
                          (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Inst_Arith_AddC (cv_x_v : cv) (cv_x_r : cv) (cv_y_v3 : cv) (cv_y_v2 : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_snd cv_x_v))
      (let cv0 := cv_div cv_x_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Pair cv0 (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 5) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Pair cv_y_v2 cv_y_v3))))))
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_fst cv_x_v)
                (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_inst_is_const cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0) (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0))) -/
def cv_word_inst_is_const (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0)))

/- HOL4: ∀cv_x_l2 cv_x_l1 cv_x_v.
    cv_PART_is_const_NIL_NIL cv_x_l2 cv_x_l1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_word_inst_is_const (cv_fst cv_x_v))
         (cv_PART_is_const_NIL_NIL cv_x_l2 (cv$Pair (cv_fst cv_x_v) cv_x_l1) (cv_snd cv_x_v))
         (cv_PART_is_const_NIL_NIL (cv$Pair (cv_fst cv_x_v) cv_x_l2) cv_x_l1 (cv_snd cv_x_v))) (cv$Pair cv_x_l1 cv_x_l2) -/
def cv_PART_is_const_NIL_NIL (cv_x_l2 : cv) (cv_x_l1 : cv) (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_word_inst_is_const (cv_fst cv_x_v))
      (cv_PART_is_const_NIL_NIL cv_x_l2 (cv.Pair (cv_fst cv_x_v) cv_x_l1) (cv_snd cv_x_v))
      (cv_PART_is_const_NIL_NIL (cv.Pair (cv_fst cv_x_v) cv_x_l2) cv_x_l1 (cv_snd cv_x_v)))
    (cv.Pair cv_x_l1 cv_x_l2)

/- HOL4: ∀cv_x_l. cv_PARTITION_is_const cv_x_l = cv_PART_is_const_NIL_NIL (cv$Num 0) (cv$Num 0) cv_x_l -/
def cv_PARTITION_is_const (cv_x_l : cv) : cv := cv_PART_is_const_NIL_NIL (cv.Num 0) (cv.Num 0) cv_x_l

/- HOL4: ∀cv_y_y_v1 cv_x_v cv_x_i.
    cv_mapi0_lam_lam_get_spillcost___ cv_x_v cv_x_i cv_y_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (let
               cv0 = cv_lrnext cv_x_i
             in
               cv_mk_BS
                 (cv_mapi0_lam_lam_get_spillcost___ (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv$Num 2) cv0))
                    cv_y_y_v1)
                 (cv_word_alloc_get_spillcost (cv_fst (cv_snd (cv_snd cv_x_v)))
                    (cv_eq (cv_lookup cv_x_i cv_y_y_v1) (cv$Num 0)))
                 (cv_mapi0_lam_lam_get_spillcost___ (cv_snd (cv_snd (cv_snd cv_x_v))) (cv_add cv_x_i cv0) cv_y_y_v1))
            (let
               cv0 = cv_lrnext cv_x_i
             in
               cv_mk_BN
                 (cv_mapi0_lam_lam_get_spillcost___ (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv$Num 2) cv0))
                    cv_y_y_v1)
                 (cv_mapi0_lam_lam_get_spillcost___ (cv_snd (cv_snd cv_x_v)) (cv_add cv_x_i cv0) cv_y_y_v1)))
         (cv$Pair (cv$Num 1)
            (cv_word_alloc_get_spillcost (cv_snd cv_x_v) (cv_eq (cv_lookup cv_x_i cv_y_y_v1) (cv$Num 0))))) (cv$Num 0) -/
def cv_mapi0_lam_lam_get_spillcost___ (cv_x_v : cv) (cv_x_i : cv) (cv_y_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (let cv0 := cv_lrnext cv_x_i;
        cv_mk_BS
          (cv_mapi0_lam_lam_get_spillcost___ (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv.Num 2) cv0)) cv_y_y_v1)
          (cv_word_alloc_get_spillcost (cv_fst (cv_snd (cv_snd cv_x_v)))
            (cv_eq (cv_lookup cv_x_i cv_y_y_v1) (cv.Num 0)))
          (cv_mapi0_lam_lam_get_spillcost___ (cv_snd (cv_snd (cv_snd cv_x_v))) (cv_add cv_x_i cv0) cv_y_y_v1))
        (let cv0 := cv_lrnext cv_x_i;
        cv_mk_BN
          (cv_mapi0_lam_lam_get_spillcost___ (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv.Num 2) cv0)) cv_y_y_v1)
          (cv_mapi0_lam_lam_get_spillcost___ (cv_snd (cv_snd cv_x_v)) (cv_add cv_x_i cv0) cv_y_y_v1)))
      (cv.Pair (cv.Num 1)
        (cv_word_alloc_get_spillcost (cv_snd cv_x_v) (cv_eq (cv_lookup cv_x_i cv_y_y_v1) (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: ∀cv_x_pt cv_y_v1.
    cv_mapi_lam_lam_get_spillcost___l cv_x_pt cv_y_v1 = cv_mapi0_lam_lam_get_spillcost___ cv_x_pt (cv$Num 0) cv_y_v1 -/
def cv_mapi_lam_lam_get_spillcost___l (cv_x_pt : cv) (cv_y_v1 : cv) : cv :=
  cv_mapi0_lam_lam_get_spillcost___ cv_x_pt (cv.Num 0) cv_y_v1

/- HOL4: ∀cv_x_v.
    cv_MAP_w2i cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (let
            cv0 = cv_fst cv_x_v
          in
            cv_if (cv_div cv0 (cv$Num 2147483648)) (cv_int_neg (cv_word_sub (cv$Num 0) cv0 (cv$Num 4294967296))) cv0)
         (cv_MAP_w2i (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_w2i (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (let cv0 := cv_fst cv_x_v;
      cv_if (cv_div cv0 (cv.Num 2147483648)) (cv_int_neg (cv_word_sub (cv.Num 0) cv0 (cv.Num 4294967296))) cv0)
      (cv_MAP_w2i (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_w2i_1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (let
            cv0 = cv_fst cv_x_v
          in
            cv_if (cv_div cv0 (cv$Num 9223372036854775808))
              (cv_int_neg (cv_word_sub (cv$Num 0) cv0 (cv$Num 18446744073709551616))) cv0)
         (cv_MAP_w2i_1 (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_w2i_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (let cv0 := cv_fst cv_x_v;
      cv_if (cv_div cv0 (cv.Num 9223372036854775808))
        (cv_int_neg (cv_word_sub (cv.Num 0) cv0 (cv.Num 18446744073709551616))) cv0)
      (cv_MAP_w2i_1 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_inst_rm_const cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Num 0) (cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0))) -/
def cv_word_inst_rm_const (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Num 0) (cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_MAP_rm_const cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_word_inst_rm_const (cv_fst cv_x_v)) (cv_MAP_rm_const (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_rm_const (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_word_inst_rm_const (cv_fst cv_x_v)) (cv_MAP_rm_const (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_p cv_aux.
    cv_stack_alloc_next_lab cv_p cv_aux =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) cv_aux
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p)) cv_aux
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p)) cv_aux
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p)) cv_aux (cv_stack_alloc_next_lab (cv_snd cv_p) cv_aux))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv_stack_alloc_next_lab (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_aux))
                     (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_p))
                        (cv_stack_alloc_next_lab (cv_snd (cv_snd cv_p)) cv_aux)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                          (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                                             (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                                (cv_max
                                                   (cv_add
                                                      (cv_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                                      (cv$Num 2)) cv_aux))) (cv$Num 0)) (cv$Num 0))
                                    (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                                       (cv_max cv_aux
                                          (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))) (cv$Num 2)))))
                                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                 (cv_max cv_aux
                                    (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))) (cv$Num 2)))
                                 (cv$Num 0)) (cv$Num 0)) cv_aux)) cv_aux)) cv_aux))) cv_aux -/
def cv_stack_alloc_next_lab (cv_p : cv) (cv_aux : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) cv_aux
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p)) cv_aux
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p)) cv_aux
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p)) cv_aux (cv_stack_alloc_next_lab (cv_snd cv_p) cv_aux))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                (cv_stack_alloc_next_lab (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_aux))
              (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_p)) (cv_stack_alloc_next_lab (cv_snd (cv_snd cv_p)) cv_aux)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                            (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                              (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                (cv_max
                                  (cv_add
                                    (cv_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                    (cv.Num 2))
                                  cv_aux)))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv_stack_alloc_next_lab (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                          (cv_max cv_aux
                            (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))) (cv.Num 2)))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                      (cv_max cv_aux (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))) (cv.Num 2)))
                      (cv.Num 0))
                    (cv.Num 0))
                  cv_aux))
              cv_aux))
          cv_aux)))
    cv_aux

/- HOL4: ∀cv_v.
    cv_stack_to_lab_compile_jump cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv_snd cv_v))) (cv$Pair (cv$Num 0) (cv$Num 0))))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_v) (cv$Num 0)))
               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)) -/
def cv_stack_to_lab_compile_jump (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv_snd cv_v))) (cv.Pair (cv.Num 0) (cv.Num 0))))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_v) (cv.Num 0)))
          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: ∀cv_t cv_p cv_n cv_m cv_conts cv_breaks.
    cv_stack_to_lab_flatten cv_t cv_p cv_n cv_m cv_conts cv_breaks =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 24) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 28) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 30) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 31) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 1) cv_m)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m)))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m)))
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m)))
            (cv_if (cv_lt (cv$Num 20) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 22) (cv_fst cv_p))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv_p) (cv$Num 1)))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 1) cv_m)) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))))
               (cv_if (cv_lt (cv$Num 18) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_fst (cv_snd cv_p))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))) (cv$Pair (cv$Num 0) cv_m))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                          (cv$Pair cv_n cv_m))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_n (cv$Pair cv_m (cv$Num 0)))) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0) (cv_add cv_m (cv$Num 1)))))
                  (cv_if (cv_lt (cv$Num 16) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_fst (cv_snd cv_p))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 0) cv_m))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                          (cv$Pair cv_n cv_m))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Pair (cv$Num 4) (cv_fst (cv_snd cv_p)))
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_n (cv$Pair cv_m (cv$Num 0)))) (cv$Num 0)))))
                        (cv$Pair (cv$Num 0) (cv_add cv_m (cv$Num 1))))))))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0) (cv$Pair cv_n (cv_stack_to_lab_find_lab (cv_snd cv_p) cv_conts)))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 1) cv_m))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair cv_n (cv_stack_to_lab_find_lab (cv_snd cv_p) cv_breaks)))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 1) cv_m)))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv_snd cv_p)))
                                 (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))) (cv$Pair (cv$Num 1) cv_m)))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv_fst (cv_snd cv_p))
                                             (cv$Pair (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_p))))
                                                (cv$Pair (cv_snd (cv_snd (cv_snd cv_p))) (cv$Num 0))))))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                        (cv$Pair (cv$Num 0) cv_m))
                     (let
                        cv0 = cv_m;
                        cv1 = cv_add cv_m (cv$Num 1);
                        cv2 =
                          cv_stack_to_lab_flatten (cv$Num 0) (cv_snd cv_p) cv_n (cv_add cv_m (cv$Num 2))
                            (cv$Pair cv0 cv_conts) (cv$Pair cv1 cv_breaks)
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_ispair (cv_snd cv2))
                             (cv$Pair
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_n (cv$Pair cv0 (cv$Num 0))))
                                                  (cv$Num 0))) (cv_fst cv2)))
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_n cv0))
                                                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair cv_n (cv$Pair cv1 (cv$Num 0))))
                                               (cv$Num 0)))))) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv2)))) (cv$Num 0))
                          (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (let
                        cv0 =
                          cv_stack_to_lab_flatten (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_n cv_m
                            cv_conts cv_breaks
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (let
                                cv1 =
                                  cv_stack_to_lab_flatten (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    cv_n (cv_snd (cv_snd cv0)) cv_conts cv_breaks
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_if (cv_ispair (cv_snd cv1))
                                     (cv_if
                                        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0))
                                           (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0))
                                           (cv$Num 0))
                                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0))
                                           (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv1))))
                                        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0))
                                           (cv$Pair
                                              (cv$Pair (cv$Num 1)
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 1)
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 0)
                                                             (cv$Pair
                                                                (cv$Pair (cv$Num 2)
                                                                   (cv$Pair
                                                                      (cv$Pair (cv$Num 1)
                                                                         (cv$Pair (cv_fst (cv_snd cv_p))
                                                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                                               (cv$Pair
                                                                                  (cv_fst
                                                                                     (cv_snd (cv_snd (cv_snd cv_p))))
                                                                                  (cv$Pair cv_n (cv_snd (cv_snd cv1)))))))
                                                                      (cv$Pair (cv$Num 0)
                                                                         (cv$Pair (cv$Num 0) (cv$Num 0))))) (cv$Num 0)))
                                                          (cv_fst cv1)))
                                                    (cv$Pair (cv$Num 0)
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 0)
                                                             (cv$Pair cv_n (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0))))
                                                          (cv$Num 0)))))
                                              (cv$Pair (cv$Num 0) (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))))
                                           (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0))
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 1)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 0)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 2)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 1)
                                                                            (cv$Pair
                                                                               (cv_stack_to_lab_negate
                                                                                  (cv_fst (cv_snd cv_p)))
                                                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                                                  (cv$Pair
                                                                                     (cv_fst
                                                                                        (cv_snd (cv_snd (cv_snd cv_p))))
                                                                                     (cv$Pair cv_n (cv_snd (cv_snd cv1)))))))
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                                                   (cv$Num 0))) (cv_fst cv0)))
                                                       (cv$Pair (cv$Num 0)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 0)
                                                                (cv$Pair cv_n (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0))))
                                                             (cv$Num 0)))))
                                                 (cv$Pair (cv$Num 0) (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))))
                                              (cv_if (cv_fst (cv_snd cv0))
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 1)
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 1)
                                                             (cv$Pair
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair
                                                                      (cv$Pair (cv$Num 0)
                                                                         (cv$Pair
                                                                            (cv$Pair (cv$Num 2)
                                                                               (cv$Pair
                                                                                  (cv$Pair (cv$Num 1)
                                                                                     (cv$Pair
                                                                                        (cv_stack_to_lab_negate
                                                                                           (cv_fst (cv_snd cv_p)))
                                                                                        (cv$Pair
                                                                                           (cv_fst
                                                                                              (cv_snd (cv_snd cv_p)))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd
                                                                                                    (cv_snd
                                                                                                       (cv_snd cv_p))))
                                                                                              (cv$Pair cv_n
                                                                                                 (cv_snd (cv_snd cv1)))))))
                                                                                  (cv$Pair (cv$Num 0)
                                                                                     (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                                                            (cv$Num 0))) (cv_fst cv0)))
                                                                (cv$Pair (cv$Num 0)
                                                                   (cv$Pair
                                                                      (cv$Pair (cv$Num 0)
                                                                         (cv$Pair cv_n
                                                                            (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0))))
                                                                      (cv$Num 0))))) (cv_fst cv1)))
                                                    (cv$Pair (cv_fst (cv_snd cv1))
                                                       (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))))
                                                 (cv_if (cv_fst (cv_snd cv1))
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 1)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 1)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 1)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair
                                                                               (cv$Pair (cv$Num 2)
                                                                                  (cv$Pair
                                                                                     (cv$Pair (cv$Num 1)
                                                                                        (cv$Pair (cv_fst (cv_snd cv_p))
                                                                                           (cv$Pair
                                                                                              (cv_fst
                                                                                                 (cv_snd (cv_snd cv_p)))
                                                                                              (cv$Pair
                                                                                                 (cv_fst
                                                                                                    (cv_snd
                                                                                                       (cv_snd
                                                                                                          (cv_snd cv_p))))
                                                                                                 (cv$Pair cv_n
                                                                                                    (cv_snd (cv_snd cv1)))))))
                                                                                     (cv$Pair (cv$Num 0)
                                                                                        (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                                                               (cv$Num 0))) (cv_fst cv1)))
                                                                   (cv$Pair (cv$Num 0)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair cv_n
                                                                               (cv$Pair (cv_snd (cv_snd cv1)) (cv$Num 0))))
                                                                         (cv$Num 0))))) (cv_fst cv0)))
                                                       (cv$Pair (cv_fst (cv_snd cv0))
                                                          (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))))
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 1)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 1)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 1)
                                                                      (cv$Pair
                                                                         (cv$Pair (cv$Num 1)
                                                                            (cv$Pair
                                                                               (cv$Pair (cv$Num 0)
                                                                                  (cv$Pair
                                                                                     (cv$Pair (cv$Num 2)
                                                                                        (cv$Pair
                                                                                           (cv$Pair (cv$Num 1)
                                                                                              (cv$Pair
                                                                                                 (cv_fst (cv_snd cv_p))
                                                                                                 (cv$Pair
                                                                                                    (cv_fst
                                                                                                       (cv_snd
                                                                                                          (cv_snd cv_p)))
                                                                                                    (cv$Pair
                                                                                                       (cv_fst
                                                                                                          (cv_snd
                                                                                                             (cv_snd
                                                                                                                (cv_snd
                                                                                                                   cv_p))))
                                                                                                       (cv$Pair cv_n
                                                                                                          (cv_snd
                                                                                                             (cv_snd cv1)))))))
                                                                                           (cv$Pair (cv$Num 0)
                                                                                              (cv$Pair (cv$Num 0)
                                                                                                 (cv$Num 0)))))
                                                                                     (cv$Num 0))) (cv_fst cv1)))
                                                                         (cv$Pair (cv$Num 0)
                                                                            (cv$Pair
                                                                               (cv$Pair (cv$Num 2)
                                                                                  (cv$Pair
                                                                                     (cv$Pair (cv$Num 0)
                                                                                        (cv$Pair cv_n
                                                                                           (cv_add (cv_snd (cv_snd cv1))
                                                                                              (cv$Num 1))))
                                                                                     (cv$Pair (cv$Num 0)
                                                                                        (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                                                               (cv$Pair
                                                                                  (cv$Pair (cv$Num 0)
                                                                                     (cv$Pair cv_n
                                                                                        (cv$Pair (cv_snd (cv_snd cv1))
                                                                                           (cv$Num 0)))) (cv$Num 0))))))
                                                                   (cv_fst cv0)))
                                                             (cv$Pair (cv$Num 0)
                                                                (cv$Pair
                                                                   (cv$Pair (cv$Num 0)
                                                                      (cv$Pair cv_n
                                                                         (cv$Pair
                                                                            (cv_add (cv_snd (cv_snd cv1)) (cv$Num 1))
                                                                            (cv$Num 0)))) (cv$Num 0)))))
                                                       (cv$Pair
                                                          (cv_if (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)) (cv$Num 0))
                                                          (cv_add (cv_snd (cv_snd cv1)) (cv$Num 2))))))))) (cv$Num 0))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_stack_to_lab_flatten (cv$Num 0) (cv_fst (cv_snd cv_p)) cv_n cv_m cv_conts cv_breaks
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_ispair (cv_snd cv0))
                             (let
                                cv1 =
                                  cv_stack_to_lab_flatten (cv$Num 0) (cv_snd (cv_snd cv_p)) cv_n (cv_snd (cv_snd cv0))
                                    cv_conts cv_breaks
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_if (cv_ispair (cv_snd cv1))
                                     (cv_if cv_t
                                        (cv$Pair
                                           (cv$Pair (cv$Num 1)
                                              (cv$Pair
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv_fst cv0)
                                                       (cv$Pair (cv$Num 0)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 0)
                                                                (cv$Pair cv_n (cv$Pair (cv$Num 1) (cv$Num 0))))
                                                             (cv$Num 0))))) (cv_fst cv1)))
                                           (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                                              (cv_snd (cv_snd cv1))))
                                        (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv_fst cv1)))
                                           (cv$Pair (cv_if (cv_fst (cv_snd cv0)) (cv$Num 1) (cv_fst (cv_snd cv1)))
                                              (cv_snd (cv_snd cv1))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                 (let
                                    cv0 =
                                      cv_stack_to_lab_flatten (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))) cv_n
                                        cv_m cv_conts cv_breaks
                                  in
                                    cv_if (cv_ispair cv0)
                                      (cv_if (cv_ispair (cv_snd cv0))
                                         (let
                                            cv1 =
                                              cv$Pair (cv$Num 1)
                                                (cv$Pair
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair
                                                                     (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                                     (cv$Pair
                                                                        (cv_fst
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))))
                                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                                         (cv$Pair
                                                            (cv_stack_to_lab_compile_jump
                                                               (cv_fst (cv_snd (cv_snd cv_p))))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 0)
                                                                  (cv$Pair
                                                                     (cv_fst
                                                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                                     (cv$Pair
                                                                        (cv_snd
                                                                           (cv_snd
                                                                              (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                                        (cv$Num 0)))) (cv$Num 0))))) (cv_fst cv0))
                                          in
                                            cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                    (let
                                                       cv2 =
                                                         cv_stack_to_lab_flatten (cv$Num 0)
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_n
                                                           (cv_snd (cv_snd cv0)) cv_conts cv_breaks
                                                     in
                                                       cv_if (cv_ispair cv2)
                                                         (cv_if (cv_ispair (cv_snd cv2))
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair cv1
                                                                     (cv$Pair (cv$Num 1)
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 1)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 2)
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair cv_n
                                                                                                   (cv_snd (cv_snd cv2))))
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair (cv$Num 0)
                                                                                                   (cv$Num 0)))))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv$Pair
                                                                                                (cv_fst
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  cv_p))))))
                                                                                                (cv$Pair
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd
                                                                                                               (cv_snd
                                                                                                                  (cv_snd
                                                                                                                     cv_p))))))
                                                                                                   (cv$Num 0))))
                                                                                          (cv$Num 0)))) (cv_fst cv2)))
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair
                                                                                 (cv$Pair (cv$Num 0)
                                                                                    (cv$Pair cv_n
                                                                                       (cv$Pair (cv_snd (cv_snd cv2))
                                                                                          (cv$Num 0)))) (cv$Num 0)))))))
                                                               (cv$Pair
                                                                  (cv_if (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv2))
                                                                     (cv$Num 0))
                                                                  (cv_add (cv_snd (cv_snd cv2)) (cv$Num 1)))) (cv$Num 0))
                                                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                              (cv$Pair cv1 (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))))
                                         (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_stack_to_lab_compile_jump (cv_fst (cv_snd (cv_snd cv_p)))) (cv$Num 0)))
                           (cv$Pair (cv$Num 1) cv_m)))
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_snd cv_p)))
                                 (cv$Pair (cv$Num 0) (cv$Num 0)))) (cv$Num 0))) (cv$Pair (cv$Num 0) cv_m))))))
      (cv_if (cv_lt (cv$Num 0) cv_p)
         (cv$Pair
            (cv$Pair (cv$Num 0)
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 0) (cv$Num 0))))
                  (cv$Num 0))) (cv$Pair (cv$Num 0) cv_m))
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) cv_m))) -/
def cv_stack_to_lab_flatten (cv_t : cv) (cv_p : cv) (cv_n : cv) (cv_m : cv) (cv_conts : cv) (cv_breaks : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 24) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 28) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 30) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 31) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 1) cv_m))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m)))
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m)))
        (cv_if (cv_lt (cv.Num 20) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_p)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m))
            (cv_if (cv_lt (cv.Num 21) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv_p) (cv.Num 1)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 1) cv_m))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m))))
          (cv_if (cv_lt (cv.Num 18) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_fst (cv_snd cv_p))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv.Pair (cv.Num 0) (cv.Num 0))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 0) cv_m))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))) (cv.Pair cv_n cv_m)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Pair
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair cv_m (cv.Num 0)))) (cv.Num 0)))))
                (cv.Pair (cv.Num 0) (cv_add cv_m (cv.Num 1)))))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_fst (cv_snd cv_p))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 0) cv_m))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))) (cv.Pair cv_n cv_m)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Pair
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Pair (cv.Num 4) (cv_fst (cv_snd cv_p)))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair cv_m (cv.Num 0)))) (cv.Num 0)))))
                (cv.Pair (cv.Num 0) (cv_add cv_m (cv.Num 1))))))))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 14) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv_stack_to_lab_find_lab (cv_snd cv_p) cv_conts)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 1) cv_m))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv_stack_to_lab_find_lab (cv_snd cv_p) cv_breaks)))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 1) cv_m)))
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv_snd cv_p))) (cv.Pair (cv.Num 0) (cv.Num 0))))
                  (cv.Num 0)))
              (cv.Pair (cv.Num 1) cv_m)))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd cv_p))
                              (cv.Pair (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_p))))
                                (cv.Pair (cv_snd (cv_snd (cv_snd cv_p))) (cv.Num 0))))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0)))
                (cv.Pair (cv.Num 0) cv_m))
              (let cv0 := cv_m;
              let cv1 := cv_add cv_m (cv.Num 1);
              let cv2 :=
                cv_stack_to_lab_flatten (cv.Num 0) (cv_snd cv_p) cv_n (cv_add cv_m (cv.Num 2)) (cv.Pair cv0 cv_conts)
                  (cv.Pair cv1 cv_breaks);
              cv_if (cv_ispair cv2)
                (cv_if (cv_ispair (cv_snd cv2))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair cv0 (cv.Num 0)))) (cv.Num 0)))
                            (cv_fst cv2)))
                        (cv.Pair (cv.Num 0)
                          (cv.Pair
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n cv0))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair cv1 (cv.Num 0)))) (cv.Num 0))))))
                    (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv2))))
                  (cv.Num 0))
                (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (let cv0 :=
                cv_stack_to_lab_flatten (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_n cv_m cv_conts
                  cv_breaks;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (let cv1 :=
                    cv_stack_to_lab_flatten (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) cv_n
                      (cv_snd (cv_snd cv0)) cv_conts cv_breaks;
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv_if
                        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0))
                          (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0)) (cv.Num 0))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv1))))
                        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 2)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv_fst (cv_snd cv_p))
                                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                    (cv.Pair cv_n (cv_snd (cv_snd cv1)))))))
                                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                        (cv.Num 0)))
                                    (cv_fst cv1)))
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))))
                                    (cv.Num 0)))))
                            (cv.Pair (cv.Num 0) (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                          (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 2)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair (cv_stack_to_lab_negate (cv_fst (cv_snd cv_p)))
                                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                      (cv.Pair cv_n (cv_snd (cv_snd cv1)))))))
                                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                          (cv.Num 0)))
                                      (cv_fst cv0)))
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))))
                                      (cv.Num 0)))))
                              (cv.Pair (cv.Num 0) (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                            (cv_if (cv_fst (cv_snd cv0))
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair
                                                (cv.Pair (cv.Num 2)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 1)
                                                      (cv.Pair (cv_stack_to_lab_negate (cv_fst (cv_snd cv_p)))
                                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                            (cv.Pair cv_n (cv_snd (cv_snd cv1)))))))
                                                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                                (cv.Num 0)))
                                            (cv_fst cv0)))
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0)
                                              (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))))
                                            (cv.Num 0)))))
                                    (cv_fst cv1)))
                                (cv.Pair (cv_fst (cv_snd cv1)) (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                              (cv_if (cv_fst (cv_snd cv1))
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 1)
                                                        (cv.Pair (cv_fst (cv_snd cv_p))
                                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                              (cv.Pair cv_n (cv_snd (cv_snd cv1)))))))
                                                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                                  (cv.Num 0)))
                                              (cv_fst cv1)))
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))))
                                              (cv.Num 0)))))
                                      (cv_fst cv0)))
                                  (cv.Pair (cv_fst (cv_snd cv0)) (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 1)
                                                            (cv.Pair (cv_fst (cv_snd cv_p))
                                                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                                  (cv.Pair cv_n (cv_snd (cv_snd cv1)))))))
                                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                                      (cv.Num 0)))
                                                  (cv_fst cv1)))
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 0)
                                                        (cv.Pair cv_n (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1))))
                                                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv1)) (cv.Num 0))))
                                                    (cv.Num 0))))))
                                          (cv_fst cv0)))
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 0)
                                            (cv.Pair cv_n
                                              (cv.Pair (cv_add (cv_snd (cv_snd cv1)) (cv.Num 1)) (cv.Num 0))))
                                          (cv.Num 0)))))
                                  (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)) (cv.Num 0))
                                    (cv_add (cv_snd (cv_snd cv1)) (cv.Num 2)))))))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (let cv0 := cv_stack_to_lab_flatten (cv.Num 0) (cv_fst (cv_snd cv_p)) cv_n cv_m cv_conts cv_breaks;
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                  (let cv1 :=
                    cv_stack_to_lab_flatten (cv.Num 0) (cv_snd (cv_snd cv_p)) cv_n (cv_snd (cv_snd cv0)) cv_conts
                      cv_breaks;
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_ispair (cv_snd cv1))
                      (cv_if cv_t
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv_fst cv0)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Pair (cv.Num 1) (cv.Num 0))))
                                      (cv.Num 0)))))
                              (cv_fst cv1)))
                          (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                            (cv_snd (cv_snd cv1))))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv_fst cv1)))
                          (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv.Num 1) (cv_fst (cv_snd cv1)))
                            (cv_snd (cv_snd cv1)))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                      (let cv0 :=
                        cv_stack_to_lab_flatten (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))) cv_n cv_m cv_conts
                          cv_breaks;
                      cv_if (cv_ispair cv0)
                        (cv_if (cv_ispair (cv_snd cv0))
                          (let cv1 :=
                            cv.Pair (cv.Num 1)
                              (cv.Pair
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 3)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))))
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                    (cv.Pair (cv_stack_to_lab_compile_jump (cv_fst (cv_snd (cv_snd cv_p))))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 0)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                            (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                              (cv.Num 0))))
                                        (cv.Num 0)))))
                                (cv_fst cv0));
                          cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                (let cv2 :=
                                  cv_stack_to_lab_flatten (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    cv_n (cv_snd (cv_snd cv0)) cv_conts cv_breaks;
                                cv_if (cv_ispair cv2)
                                  (cv_if (cv_ispair (cv_snd cv2))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair cv1
                                          (cv.Pair (cv.Num 1)
                                            (cv.Pair
                                              (cv.Pair (cv.Num 1)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair
                                                      (cv.Pair (cv.Num 2)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 0) (cv.Pair cv_n (cv_snd (cv_snd cv2))))
                                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 0)
                                                          (cv.Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                            (cv.Pair
                                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                              (cv.Num 0))))
                                                        (cv.Num 0))))
                                                  (cv_fst cv2)))
                                              (cv.Pair (cv.Num 0)
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 0)
                                                    (cv.Pair cv_n (cv.Pair (cv_snd (cv_snd cv2)) (cv.Num 0))))
                                                  (cv.Num 0)))))))
                                      (cv.Pair (cv_if (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv2)) (cv.Num 0))
                                        (cv_add (cv_snd (cv_snd cv2)) (cv.Num 1))))
                                    (cv.Num 0))
                                  (cv.Num 0))
                                (cv.Num 0))
                              (cv.Num 0))
                            (cv.Pair cv1 (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_stack_to_lab_compile_jump (cv_fst (cv_snd (cv_snd cv_p)))) (cv.Num 0)))
                  (cv.Pair (cv.Num 1) cv_m)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p)) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m))
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_snd cv_p))) (cv.Pair (cv.Num 0) (cv.Num 0))))
                  (cv.Num 0)))
              (cv.Pair (cv.Num 0) cv_m))))))
    (cv_if (cv_lt (cv.Num 0) cv_p)
      (cv.Pair
        (cv.Pair (cv.Num 0)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Pair (cv.Num 0) (cv.Num 0))))
            (cv.Num 0)))
        (cv.Pair (cv.Num 0) cv_m))
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) cv_m)))

/- HOL4: ∀cv_v.
    cv_stack_to_lab_is_Seq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv$Num 0) (cv$Num 1))
                  (cv$Num 0)) (cv$Num 0)))) (cv$Num 0) -/
def cv_stack_to_lab_is_Seq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v)) (cv.Num 0) (cv.Num 1))
            (cv.Num 0))
          (cv.Num 0))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stack_to_lab_prog_to_section cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 =
              cv_stack_to_lab_flatten (cv$Num 1) (cv_fst (cv_snd cv_v)) (cv_fst cv_v)
                (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_v)) (cv$Num 2)) (cv$Num 0) (cv$Num 0)
          in
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_snd cv0))
                 (cv$Pair (cv_fst cv_v)
                    (cv$Pair
                       (cv_misc_append
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_fst cv0)
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_fst cv_v)
                                            (cv$Pair
                                               (cv_if (cv_stack_to_lab_is_Seq (cv_fst (cv_snd cv_v)))
                                                  (cv_snd (cv_snd cv0)) (cv$Num 1)) (cv$Num 0)))) (cv$Num 0))))))
                       (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_stack_to_lab_prog_to_section (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 :=
        cv_stack_to_lab_flatten (cv.Num 1) (cv_fst (cv_snd cv_v)) (cv_fst cv_v)
          (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_v)) (cv.Num 2)) (cv.Num 0) (cv.Num 0);
      cv_if (cv_ispair cv0)
        (cv_if (cv_ispair (cv_snd cv0))
          (cv.Pair (cv_fst cv_v)
            (cv.Pair
              (cv_misc_append
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_fst cv0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst cv_v)
                            (cv.Pair
                              (cv_if (cv_stack_to_lab_is_Seq (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv0)) (cv.Num 1))
                              (cv.Num 0))))
                        (cv.Num 0))))))
              (cv_snd (cv_snd cv_v))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_prog_to_section cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_stack_to_lab_prog_to_section (cv_fst cv_x_v)) (cv_MAP_prog_to_section (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_prog_to_section (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_stack_to_lab_prog_to_section (cv_fst cv_x_v)) (cv_MAP_prog_to_section (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_f cv_v.
    cv_stack_names_ri_find_name cv_f cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_misc_tlookup cv_f (cv_snd cv_v))) (cv$Num 0)) -/
def cv_stack_names_ri_find_name (cv_f : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_misc_tlookup cv_f (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv_f cv_i.
    cv_stack_names_inst_find_name cv_f cv_i =
    cv_if (cv_ispair cv_i)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_i))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_i))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_i)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_i)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 15)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 14)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i)))))))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 13)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 12)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 11)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_i)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 7)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                        (cv_if (cv_ispair (cv_snd cv_i))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))) (cv$Num 0))))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_fst (cv_snd cv_i))
                     (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_i))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_i)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_i)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 9)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                       (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 8)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                       (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 7)
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                    (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_i)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                    (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                    (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_i)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_i)))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                       (cv$Pair
                                          (cv_misc_tlookup cv_f
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                          (cv_misc_tlookup cv_f
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                       (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                    (cv_stack_names_ri_find_name cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
                     (cv_if (cv_ispair (cv_snd cv_i))
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                       (cv_stack_names_ri_find_name cv_f
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))) (cv$Num 0)))))
            (cv$Pair (cv$Num 1) (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_i))) (cv_snd (cv_snd cv_i))))))
      (cv$Num 0) -/
def cv_stack_names_inst_find_name (cv_f : cv) (cv_i : cv) : cv :=
  cv_if (cv_ispair cv_i)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_i))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_i))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_i)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_i)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i)))))))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 13)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 12)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 10)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_i)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 7)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv_i))) (cv_snd (cv_snd (cv_snd cv_i))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                (cv_if (cv_ispair (cv_snd cv_i))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
                  (cv.Num 0))))))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_i))
              (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_i))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_i)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_i)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 9)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                          (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                          (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 7)
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_i)))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_i)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_i)))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                          (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                            (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                          (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_stack_names_ri_find_name cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
              (cv_if (cv_ispair (cv_snd cv_i))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_i)))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                          (cv_stack_names_ri_find_name cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))))))
                (cv.Num 0)))))
        (cv.Pair (cv.Num 1) (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_i))) (cv_snd (cv_snd cv_i))))))
    (cv.Num 0)

/- HOL4: ∀cv_p cv_f.
    cv_stack_names_comp cv_f cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 24) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 28) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 30) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 31) (cv_fst cv_p)) (cv$Pair (cv$Num 32) (cv_misc_tlookup cv_f (cv_snd cv_p)))
                     (cv$Pair (cv$Num 31) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
                  (cv_if (cv_lt (cv$Num 29) (cv_fst cv_p)) (cv$Pair (cv$Num 30) (cv_snd cv_p))
                     (cv$Pair (cv$Num 29) (cv_snd cv_p))))
               (cv_if (cv_lt (cv$Num 26) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 27) (cv_fst cv_p))
                     (cv$Pair (cv$Num 28) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
                     (cv$Pair (cv$Num 27) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
                  (cv_if (cv_lt (cv$Num 25) (cv_fst cv_p))
                     (cv$Pair (cv$Num 26) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
                     (cv$Pair (cv$Num 25) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
            (cv_if (cv_lt (cv$Num 20) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 22) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 23) (cv_fst cv_p)) (cv$Pair (cv$Num 24) (cv_snd cv_p))
                     (cv$Pair (cv$Num 23) (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_p)) (cv$Pair (cv$Num 22) (cv_snd cv_p))
                     (cv$Pair (cv$Num 21) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))))
               (cv_if (cv_lt (cv$Num 18) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                        (cv$Pair (cv$Num 20)
                           (cv$Pair (cv_fst (cv_snd cv_p))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))) (cv$Num 0))
                     (cv$Pair (cv$Num 19)
                        (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv$Pair
                                       (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                       (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))))
                  (cv_if (cv_lt (cv$Num 16) (cv_fst cv_p))
                     (cv$Pair (cv$Num 18)
                        (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 16)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                                 (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv$Pair
                                       (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                       (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))))))))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_p)) (cv$Pair (cv$Num 15) (cv_snd cv_p))
                     (cv$Pair (cv$Num 14) (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p)) (cv$Pair (cv$Num 13) (cv_misc_tlookup cv_f (cv_snd cv_p)))
                     (cv$Pair (cv$Num 12) (cv_misc_tlookup cv_f (cv_snd cv_p)))))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p))
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 10) (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 8) (cv_stack_names_comp cv_f (cv_snd cv_p))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv$Pair (cv_stack_names_ri_find_name cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                                 (cv$Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv_stack_names_comp cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd cv_p)))
                           (cv_stack_names_comp cv_f (cv_snd (cv_snd cv_p))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv$Pair (cv$Num 5)
                        (cv$Pair
                           (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                             (cv$Pair
                                                (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                       (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                           (cv$Pair (cv_stack_names_dest_find_name cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))) (cv$Num 0))
                                    (cv$Num 0)) (cv$Num 0)))))
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
                     (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
                  (cv$Pair (cv$Num 1) (cv_stack_names_inst_find_name cv_f (cv_snd cv_p)))))))
      (cv_if (cv_lt (cv$Num 0) cv_p) (cv$Num 17) (cv$Num 0)) -/
def cv_stack_names_comp (cv_f : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 24) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 28) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 30) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 31) (cv_fst cv_p)) (cv.Pair (cv.Num 32) (cv_misc_tlookup cv_f (cv_snd cv_p)))
              (cv.Pair (cv.Num 31) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
            (cv_if (cv_lt (cv.Num 29) (cv_fst cv_p)) (cv.Pair (cv.Num 30) (cv_snd cv_p))
              (cv.Pair (cv.Num 29) (cv_snd cv_p))))
          (cv_if (cv_lt (cv.Num 26) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 27) (cv_fst cv_p))
              (cv.Pair (cv.Num 28) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
              (cv.Pair (cv.Num 27) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
            (cv_if (cv_lt (cv.Num 25) (cv_fst cv_p))
              (cv.Pair (cv.Num 26) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
              (cv.Pair (cv.Num 25) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
        (cv_if (cv_lt (cv.Num 20) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_p)) (cv.Pair (cv.Num 24) (cv_snd cv_p))
              (cv.Pair (cv.Num 23) (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 21) (cv_fst cv_p)) (cv.Pair (cv.Num 22) (cv_snd cv_p))
              (cv.Pair (cv.Num 21) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))))
          (cv_if (cv_lt (cv.Num 18) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                (cv.Pair (cv.Num 20)
                  (cv.Pair (cv_fst (cv_snd cv_p))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                (cv.Num 0))
              (cv.Pair (cv.Num 19)
                (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                          (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_p))
              (cv.Pair (cv.Num 18)
                (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 16)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                    (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                      (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                          (cv_misc_tlookup cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))))))))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 14) (cv_fst cv_p)) (cv.Pair (cv.Num 15) (cv_snd cv_p))
              (cv.Pair (cv.Num 14) (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p)) (cv.Pair (cv.Num 13) (cv_misc_tlookup cv_f (cv_snd cv_p)))
              (cv.Pair (cv.Num 12) (cv_misc_tlookup cv_f (cv_snd cv_p)))))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p))
              (cv.Pair (cv.Num 11)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 10) (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd cv_p)))
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p)))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 8) (cv_stack_names_comp cv_f (cv_snd cv_p))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                    (cv.Pair (cv_stack_names_ri_find_name cv_f (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))))
                      (cv.Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv_stack_names_comp cv_f (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd cv_p)))
                  (cv_stack_names_comp cv_f (cv_snd (cv_snd cv_p))))))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv.Pair (cv.Num 5)
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                    (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv.Pair (cv_misc_tlookup cv_f (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Pair (cv_stack_names_dest_find_name cv_f (cv_fst (cv_snd (cv_snd cv_p))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0)))))
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
              (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p))))
              (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))
            (cv.Pair (cv.Num 1) (cv_stack_names_inst_find_name cv_f (cv_snd cv_p)))))))
    (cv_if (cv_lt (cv.Num 0) cv_p) (cv.Num 17) (cv.Num 0))

/- HOL4: ∀cv_f cv_v.
    cv_stack_names_prog_comp cv_f cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v) (cv$Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_stack_names_prog_comp (cv_f : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v) (cv.Pair (cv_stack_names_comp cv_f (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_y_f cv_x_v.
    cv_MAP_prog_comp cv_x_v cv_y_f =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_stack_names_prog_comp cv_y_f (cv_fst cv_x_v)) (cv_MAP_prog_comp (cv_snd cv_x_v) cv_y_f)) (cv$Num 0) -/
def cv_MAP_prog_comp (cv_x_v : cv) (cv_y_f : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_stack_names_prog_comp cv_y_f (cv_fst cv_x_v)) (cv_MAP_prog_comp (cv_snd cv_x_v) cv_y_f)) (cv.Num 0)

/- HOL4: ∀cv_p cv_n cv_m.
    cv_stack_alloc_comp cv_n cv_m cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) (cv$Pair cv_p cv_m)
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p)) (cv$Pair cv_p cv_m)
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_n cv_m))))
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv$Num 0))))
                           (cv_add cv_m (cv$Num 1))) (cv$Pair cv_p cv_m))
                     (cv$Pair
                        (cv$Pair (cv$Num 5)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair cv_n cv_m))))
                              (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Num 0)))) (cv_add cv_m (cv$Num 1))))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p)) (cv$Pair cv_p cv_m)
                     (let
                        cv0 = cv_stack_alloc_comp cv_n cv_m (cv_snd cv_p)
                      in
                        cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 8) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (let
                        cv0 = cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 =
                               cv_stack_alloc_comp cv_n (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair
                                  (cv$Pair (cv$Num 7)
                                     (cv$Pair (cv_fst (cv_snd cv_p))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                              (cv$Pair (cv_fst cv0) (cv_fst cv1)))))) (cv_snd cv1)) (cv$Num 0))
                          (cv$Num 0))
                     (let
                        cv0 = cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd cv_p))
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_stack_alloc_comp cv_n (cv_snd cv0) (cv_snd (cv_snd cv_p))
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                               (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                 (let
                                    cv0 = cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                                  in
                                    cv_if (cv_ispair cv0)
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                               (let
                                                  cv1 =
                                                    cv_stack_alloc_comp cv_n (cv_snd cv0)
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                                in
                                                  cv_if (cv_ispair cv1)
                                                    (cv$Pair
                                                       (cv$Pair (cv$Num 5)
                                                          (cv$Pair
                                                             (cv$Pair (cv$Num 1)
                                                                (cv$Pair (cv_fst cv0)
                                                                   (cv$Pair
                                                                      (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                                      (cv$Pair
                                                                         (cv_fst
                                                                            (cv_snd
                                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                                         (cv_snd
                                                                            (cv_snd
                                                                               (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                                (cv$Pair (cv$Num 1)
                                                                   (cv$Pair (cv_fst cv1)
                                                                      (cv$Pair
                                                                         (cv_fst
                                                                            (cv_snd
                                                                               (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                                         (cv_snd
                                                                            (cv_snd
                                                                               (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                                                       (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 5)
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 1)
                                                     (cv$Pair (cv_fst cv0)
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                           (cv$Pair
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv$Num 0)))) (cv_snd cv0)))
                                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair
                           (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv$Num 0))))
                           cv_m)) (cv$Pair cv_p cv_m))) (cv$Pair cv_p cv_m)))) (cv$Pair cv_p cv_m) -/
def cv_stack_alloc_comp (cv_n : cv) (cv_m : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) (cv.Pair cv_p cv_m)
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p)) (cv.Pair cv_p cv_m)
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_n cv_m))))
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))) (cv.Num 0))))
                  (cv_add cv_m (cv.Num 1)))
                (cv.Pair cv_p cv_m))
              (cv.Pair
                (cv.Pair (cv.Num 5)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair cv_n cv_m))))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Num 0))))
                (cv_add cv_m (cv.Num 1))))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p)) (cv.Pair cv_p cv_m)
              (let cv0 := cv_stack_alloc_comp cv_n cv_m (cv_snd cv_p);
              cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 8) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (let cv0 := cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))));
              cv_if (cv_ispair cv0)
                (let cv1 := cv_stack_alloc_comp cv_n (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))));
                cv_if (cv_ispair cv1)
                  (cv.Pair
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv_fst (cv_snd cv_p))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p)))) (cv.Pair (cv_fst cv0) (cv_fst cv1))))))
                    (cv_snd cv1))
                  (cv.Num 0))
                (cv.Num 0))
              (let cv0 := cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd cv_p));
              cv_if (cv_ispair cv0)
                (let cv1 := cv_stack_alloc_comp cv_n (cv_snd cv0) (cv_snd (cv_snd cv_p));
                cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                      (let cv0 := cv_stack_alloc_comp cv_n cv_m (cv_fst (cv_snd (cv_fst (cv_snd cv_p))));
                      cv_if (cv_ispair cv0)
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                              (let cv1 :=
                                cv_stack_alloc_comp cv_n (cv_snd cv0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))));
                              cv_if (cv_ispair cv1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 5)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv_fst cv0)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                        (cv.Pair (cv.Num 1)
                                          (cv.Pair (cv_fst cv1)
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                                  (cv_snd cv1))
                                (cv.Num 0))
                              (cv.Num 0))
                            (cv.Num 0))
                          (cv.Pair
                            (cv.Pair (cv.Num 5)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_fst cv0)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv.Num 0))))
                            (cv_snd cv0)))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv.Num 0))))
                  cv_m))
              (cv.Pair cv_p cv_m)))
          (cv.Pair cv_p cv_m))))
    (cv.Pair cv_p cv_m)

/- HOL4: ∀cv_v.
    cv_stack_alloc_prog_comp cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v)
            (cv$Pair
               (cv_fst
                  (cv_stack_alloc_comp (cv_fst cv_v) (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_v)) (cv$Num 2))
                     (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0) -/
def cv_stack_alloc_prog_comp (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v)
        (cv.Pair
          (cv_fst
            (cv_stack_alloc_comp (cv_fst cv_v) (cv_stack_alloc_next_lab (cv_fst (cv_snd cv_v)) (cv.Num 2))
              (cv_fst (cv_snd cv_v))))
          (cv_snd (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_prog_comp_2 cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_stack_alloc_prog_comp (cv_fst cv_x_v)) (cv_MAP_prog_comp_2 (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_prog_comp_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_stack_alloc_prog_comp (cv_fst cv_x_v)) (cv_MAP_prog_comp_2 (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stackLang_list_Seq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv_fst cv_v) (cv_stackLang_list_Seq (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
         (cv_fst cv_v)) (cv$Num 0) -/
def cv_stackLang_list_Seq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv_fst cv_v) (cv_stackLang_list_Seq (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv_fst cv_v))
    (cv.Num 0)

/- HOL4: ∀cv_aw cv_t1 cv_t2.
    cv_stack_remove_copy_each cv_aw cv_t1 cv_t2 =
    cv$Pair (cv$Num 8)
      (cv$Pair (cv$Num 7)
         (cv$Pair (cv$Num 4)
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                  (cv$Pair
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_t1 (cv$Pair cv_t2 (cv$Num 0))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair cv_t2 (cv$Pair cv_t2 (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 1))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv$Num 0)
                                                            (cv$Pair cv_t1
                                                               (cv$Pair cv_t1 (cv$Pair (cv$Num 0) (cv$Num 3)))))))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Num 1))))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv$Num 4) (cv$Pair cv_t1 (cv$Pair (cv$Num 2) (cv$Num 0))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                          (cv$Num 0)))))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))) -/
def cv_stack_remove_copy_each (cv_aw : cv) (cv_t1 : cv) (cv_t2 : cv) : cv :=
  cv.Pair (cv.Num 8)
    (cv.Pair (cv.Num 7)
      (cv.Pair (cv.Num 4)
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
            (cv.Pair
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_t1 (cv.Pair cv_t2 (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair cv_t2 (cv.Pair cv_t2 (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 7)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 1))
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair cv_t1 (cv.Pair cv_t1 (cv.Pair (cv.Num 0) (cv.Num 3)))))))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair cv_t1 (cv.Pair (cv.Num 2) (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 14) (cv.Num 0)))))))

/- HOL4: ∀cv_aw cv_t1 cv_t2.
    cv_stack_remove_copy_loop cv_aw cv_t1 cv_t2 =
    cv_stackLang_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair cv_t2 (cv$Num 0))))))
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 0) (cv$Pair cv_t2 (cv$Pair cv_t2 (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
            (cv$Pair
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv$Num 7)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 1) (cv$Num 0))
                              (cv$Pair
                                 (cv_stackLang_list_Seq
                                    (cv$Pair (cv_stack_remove_copy_each cv_aw cv_t1 cv_t2)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 3)
                                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair cv_t2 (cv$Num 0))))))
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair cv_t2
                                                            (cv$Pair cv_t2
                                                               (cv$Pair (cv$Num 1) (cv_asm_arch_bytes cv_aw))))))))
                                             (cv$Num 0))))) (cv$Pair (cv$Num 14) (cv$Num 0))))))))
               (cv$Pair (cv_stack_remove_copy_each cv_aw cv_t1 cv_t2) (cv$Num 0))))) -/
def cv_stack_remove_copy_loop (cv_aw : cv) (cv_t1 : cv) (cv_t2 : cv) : cv :=
  cv_stackLang_list_Seq
    (cv.Pair
      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair cv_t2 (cv.Num 0))))))
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 0) (cv.Pair cv_t2 (cv.Pair cv_t2 (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
        (cv.Pair
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv.Num 7)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Num 0))
                    (cv.Pair
                      (cv_stackLang_list_Seq
                        (cv.Pair (cv_stack_remove_copy_each cv_aw cv_t1 cv_t2)
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair cv_t2 (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair cv_t2 (cv.Pair cv_t2 (cv.Pair (cv.Num 1) (cv_asm_arch_bytes cv_aw))))))))
                              (cv.Num 0)))))
                      (cv.Pair (cv.Num 14) (cv.Num 0))))))))
          (cv.Pair (cv_stack_remove_copy_each cv_aw cv_t1 cv_t2) (cv.Num 0)))))

/- HOL4: ∀cv_w.
    cv_stack_remove_halt_inst cv_w =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) cv_w))) (cv$Pair (cv$Num 32) (cv$Num 1))) -/
def cv_stack_remove_halt_inst (cv_w : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) cv_w))) (cv.Pair (cv.Num 32) (cv.Num 1)))

/- HOL4: ∀cv_aw cv_n. cv_stack_remove_word_offset cv_aw cv_n = cv_mul (cv_asm_arch_bytes cv_aw) cv_n -/
def cv_stack_remove_word_offset (cv_aw : cv) (cv_n : cv) : cv := cv_mul (cv_asm_arch_bytes cv_aw) cv_n

/- HOL4: ∀cv_aw cv_jump cv_k cv_n.
    cv_stack_remove_single_stack_alloc cv_aw cv_jump cv_k cv_n =
    cv_if cv_jump
      (cv$Pair (cv$Num 6)
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
            (cv$Pair (cv$Num 9) (cv$Pair cv_k (cv$Pair (cv_add cv_k (cv$Num 1)) (cv$Num 2))))))
      (cv$Pair (cv$Num 6)
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 1)
                  (cv$Pair cv_k
                     (cv$Pair (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 1)))
                        (cv$Pair (cv_stack_remove_halt_inst (cv$Num 2)) (cv$Num 0)))))))) -/
def cv_stack_remove_single_stack_alloc (cv_aw : cv) (cv_jump : cv) (cv_k : cv) (cv_n : cv) : cv :=
  cv_if cv_jump
    (cv.Pair (cv.Num 6)
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 1)
                (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
        (cv.Pair (cv.Num 9) (cv.Pair cv_k (cv.Pair (cv_add cv_k (cv.Num 1)) (cv.Num 2))))))
    (cv.Pair (cv.Num 6)
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 1)
                (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv.Num 1)
            (cv.Pair cv_k
              (cv.Pair (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 1)))
                (cv.Pair (cv_stack_remove_halt_inst (cv.Num 2)) (cv.Num 0))))))))

/- HOL4: ∀cv_n cv_k cv_jump cv_aw.
    cv_stack_remove_stack_alloc cv_aw cv_jump cv_k cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 255) cv_n)) (cv_stack_remove_single_stack_alloc cv_aw cv_jump cv_k cv_n)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv_stack_remove_single_stack_alloc cv_aw cv_jump cv_k (cv$Num 255))
               (cv_stack_remove_stack_alloc cv_aw cv_jump cv_k (cv_sub cv_n (cv$Num 255)))))) (cv$Num 0) -/
def cv_stack_remove_stack_alloc (cv_aw : cv) (cv_jump : cv) (cv_k : cv) (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 255) cv_n)) (cv_stack_remove_single_stack_alloc cv_aw cv_jump cv_k cv_n)
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv_stack_remove_single_stack_alloc cv_aw cv_jump cv_k (cv.Num 255))
          (cv_stack_remove_stack_alloc cv_aw cv_jump cv_k (cv_sub cv_n (cv.Num 255))))))
    (cv.Num 0)

/- HOL4: ∀cv_aw cv_k cv_n.
    cv_stack_remove_single_stack_free cv_aw cv_k cv_n =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Num 2)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 0)
               (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))) -/
def cv_stack_remove_single_stack_free (cv_aw : cv) (cv_k : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Num 2)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 0)
          (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw cv_n)))))))

/- HOL4: ∀cv_n cv_k cv_aw.
    cv_stack_remove_stack_free cv_aw cv_k cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 255) cv_n)) (cv_stack_remove_single_stack_free cv_aw cv_k cv_n)
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv_stack_remove_single_stack_free cv_aw cv_k (cv$Num 255))
               (cv_stack_remove_stack_free cv_aw cv_k (cv_sub cv_n (cv$Num 255)))))) (cv$Num 0) -/
def cv_stack_remove_stack_free (cv_aw : cv) (cv_k : cv) (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv_if (cv_sub (cv.Num 1) (cv_lt (cv.Num 255) cv_n)) (cv_stack_remove_single_stack_free cv_aw cv_k cv_n)
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv_stack_remove_single_stack_free cv_aw cv_k (cv.Num 255))
          (cv_stack_remove_stack_free cv_aw cv_k (cv_sub cv_n (cv.Num 255))))))
    (cv.Num 0)

/- HOL4: ∀cv_r cv_n cv_aw.
    cv_stack_remove_upshift cv_aw cv_r cv_n =
    cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 255) cv_n))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 0)
                  (cv$Pair cv_r (cv$Pair cv_r (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
      (cv$Pair (cv$Num 6)
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair cv_r
                           (cv$Pair cv_r (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw (cv$Num 255)))))))))
            (cv_stack_remove_upshift cv_aw cv_r (cv_sub cv_n (cv$Num 255))))) -/
def cv_stack_remove_upshift : cv → cv → cv → cv
  | cv_aw, cv_r, cv_n =>
    if h : c2b (cv_sub (cv.Num 1) (cv_lt (cv.Num 255) cv_n)) then
      cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 0)
              (cv.Pair cv_r (cv.Pair cv_r (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw cv_n)))))))
    else
      cv.Pair (cv.Num 6)
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair cv_r (cv.Pair cv_r (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw (cv.Num 255)))))))))
          (cv_stack_remove_upshift cv_aw cv_r (cv_sub cv_n (cv.Num 255))))
  termination_by _ _ n => c2n n
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_aw cv_r cv_n.
    cv_stack_remove_stack_load cv_aw cv_r cv_n =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv_stack_remove_upshift cv_aw cv_r cv_n)
         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_r (cv$Pair cv_r (cv$Num 0))))))) -/
def cv_stack_remove_stack_load (cv_aw : cv) (cv_r : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair (cv_stack_remove_upshift cv_aw cv_r cv_n)
      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_r (cv.Pair cv_r (cv.Num 0)))))))

/- HOL4: ∀cv_r cv_n cv_aw.
    cv_stack_remove_downshift cv_aw cv_r cv_n =
    cv_if (cv_sub (cv$Num 1) (cv_lt (cv$Num 255) cv_n))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 1)
                  (cv$Pair cv_r (cv$Pair cv_r (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw cv_n))))))))
      (cv$Pair (cv$Num 6)
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair cv_r
                           (cv$Pair cv_r (cv$Pair (cv$Num 1) (cv_stack_remove_word_offset cv_aw (cv$Num 255)))))))))
            (cv_stack_remove_downshift cv_aw cv_r (cv_sub cv_n (cv$Num 255))))) -/
def cv_stack_remove_downshift : cv → cv → cv → cv
  | cv_aw, cv_r, cv_n =>
    if h : c2b (cv_sub (cv.Num 1) (cv_lt (cv.Num 255) cv_n)) then
      cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 1)
              (cv.Pair cv_r (cv.Pair cv_r (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw cv_n)))))))
    else
      cv.Pair (cv.Num 6)
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair cv_r (cv.Pair cv_r (cv.Pair (cv.Num 1) (cv_stack_remove_word_offset cv_aw (cv.Num 255)))))))))
          (cv_stack_remove_downshift cv_aw cv_r (cv_sub cv_n (cv.Num 255))))
  termination_by _ _ n => c2n n
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_aw cv_k cv_r cv_n.
    cv_stack_remove_stack_store cv_aw cv_k cv_r cv_n =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv_stack_remove_upshift cv_aw cv_k cv_n)
         (cv$Pair (cv$Num 6)
            (cv$Pair
               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair cv_r (cv$Pair cv_k (cv$Num 0))))))
               (cv_stack_remove_downshift cv_aw cv_k cv_n)))) -/
def cv_stack_remove_stack_store (cv_aw : cv) (cv_k : cv) (cv_r : cv) (cv_n : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair (cv_stack_remove_upshift cv_aw cv_k cv_n)
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair cv_r (cv.Pair cv_k (cv.Num 0))))))
          (cv_stack_remove_downshift cv_aw cv_k cv_n))))

/- HOL4: ∀cv_aw cv_name.
    cv_stack_remove_store_offset cv_aw cv_name =
    cv_int_neg (cv_stack_remove_word_offset cv_aw (cv_stack_remove_store_pos cv_name)) -/
def cv_stack_remove_store_offset (cv_aw : cv) (cv_name : cv) : cv :=
  cv_int_neg (cv_stack_remove_word_offset cv_aw (cv_stack_remove_store_pos cv_name))

/- HOL4: ∀cv_p cv_off cv_k cv_jump cv_aw.
    cv_stack_remove_comp cv_aw cv_jump cv_off cv_k cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 24) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 28) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 30) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 31) (cv_fst cv_p)) (cv$Pair (cv$Num 32) (cv_snd cv_p))
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv_fst (cv_snd cv_p))
                                       (cv$Pair (cv_add cv_k (cv$Num 1)) (cv_stack_remove_store_offset cv_aw (cv$Num 5)))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv_fst (cv_snd cv_p))
                                             (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_p)))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv_fst (cv_snd cv_p))
                                                (cv$Pair (cv_fst (cv_snd cv_p))
                                                   (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv$Num 3)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Num 0))))))
                                    (cv$Num 0)))))))
                  (cv_if (cv_lt (cv$Num 29) (cv_fst cv_p))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_snd cv_p)
                                          (cv$Pair (cv_snd cv_p) (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair cv_k
                                                (cv$Pair (cv_add cv_k (cv$Num 1))
                                                   (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 1)))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 0) (cv_snd cv_p))))))))))))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair
                           (cv$Pair (cv$Num 6)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_snd cv_p) (cv$Pair cv_k (cv$Pair (cv$Num 0) cv_k)))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv_snd cv_p)
                                                (cv$Pair (cv_snd cv_p) (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 1)))))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_snd cv_p)
                                          (cv$Pair (cv_snd cv_p) (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))))))
               (cv_if (cv_lt (cv$Num 26) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 27) (cv_fst cv_p))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair
                           (cv$Pair (cv$Num 6)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_fst (cv_snd cv_p))
                                                (cv$Pair (cv_snd (cv_snd cv_p))
                                                   (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_p)))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv_fst (cv_snd cv_p))
                                                (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair (cv$Num 0) cv_k)))))))))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Num 0))))))))
                     (let
                        cv0 = cv_stack_remove_word_offset cv_aw (cv_snd (cv_snd cv_p))
                      in
                        cv_if (cv_asm_int_offset_ok cv_off cv0)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair cv_k cv0)))))
                          (cv$Pair (cv$Num 6)
                             (cv$Pair
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 3)
                                            (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair cv_k (cv$Pair (cv$Num 0) cv_k)))))))
                                (cv_stack_remove_stack_load cv_aw (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
                  (cv_if (cv_lt (cv$Num 25) (cv_fst cv_p))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_p)))))))))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair cv_k (cv$Num 0))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair cv_k (cv$Pair cv_k (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_p)))))))))))))
                     (let
                        cv0 = cv_stack_remove_word_offset cv_aw (cv_snd (cv_snd cv_p))
                      in
                        cv_if (cv_asm_int_offset_ok cv_off cv0)
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Pair cv_k cv0)))))
                          (cv_stack_remove_stack_store cv_aw cv_k (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
            (cv_if (cv_lt (cv$Num 20) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 22) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 23) (cv_fst cv_p)) (cv_stack_remove_stack_free cv_aw cv_k (cv_snd cv_p))
                     (cv_stack_remove_stack_alloc cv_aw cv_jump cv_k (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_p)) (cv$Pair (cv$Num 22) (cv_snd cv_p))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv_snd (cv_snd cv_p)) (cv$Pair (cv_fst (cv_snd cv_p)) (cv$Num 0))))))))
               (cv_if (cv_lt (cv$Num 18) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p))
                     (cv$Pair (cv$Num 20)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 19)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))))
                  (cv_if (cv_lt (cv$Num 16) (cv_fst cv_p))
                     (cv$Pair (cv$Num 18)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 16)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))))))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_p)) (cv$Pair (cv$Num 15) (cv_snd cv_p))
                     (cv$Pair (cv$Num 14) (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p)) (cv$Pair (cv$Num 13) (cv_snd cv_p))
                     (cv$Pair (cv$Num 12) (cv_snd cv_p))))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p))
                     (cv_stackLang_list_Seq
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                       (cv$Pair (cv_add cv_k (cv$Num 1)) (cv_stack_remove_store_offset cv_aw (cv$Num 5)))))))
                           (cv$Pair
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                   (cv$Pair (cv$Num 1) (cv_asm_arch_shift cv_aw))))))))
                                 (cv$Pair
                                    (cv_stack_remove_copy_loop cv_aw (cv_fst (cv_snd cv_p))
                                       (cv_fst (cv_snd (cv_snd cv_p))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv_fst (cv_snd cv_p))
                                                      (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Num 1))))))))
                                          (cv$Num 0)))))))) (cv$Pair (cv$Num 10) (cv_snd cv_p)))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
                     (cv$Pair (cv$Num 8) (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_snd cv_p))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv$Pair
                                    (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_fst (cv_snd cv_p)))
                           (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_snd (cv_snd cv_p))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv$Pair (cv$Num 5)
                        (cv$Pair
                           (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                                                (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                       (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair
                                             (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))) (cv$Num 0))
                                    (cv$Num 0)) (cv$Num 0)))))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv_fst (cv_snd cv_p))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                    (cv$Pair (cv_snd (cv_snd (cv_snd cv_p)))
                                       (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 2)))))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p))
                     (cv_if (cv_eq (cv_fst (cv_snd cv_p)) (cv$Num 6))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_add cv_k (cv$Num 2))
                                       (cv$Pair (cv_snd (cv_snd cv_p)) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_p)))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv_snd (cv_snd cv_p))
                                    (cv$Pair (cv_add cv_k (cv$Num 1))
                                       (cv_stack_remove_store_offset cv_aw (cv_fst (cv_snd cv_p)))))))))
                     (cv_if (cv_eq (cv_snd (cv_snd cv_p)) (cv$Num 6))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd cv_p))
                                       (cv$Pair (cv_add cv_k (cv$Num 2)) (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 2)))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 3)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd cv_p))
                                    (cv$Pair (cv_add cv_k (cv$Num 1))
                                       (cv_stack_remove_store_offset cv_aw (cv_snd (cv_snd cv_p))))))))))
                  (cv$Pair (cv$Num 1) (cv_snd cv_p)))))) (cv_if (cv_lt (cv$Num 0) cv_p) (cv$Num 17) (cv$Num 0)) -/
def cv_stack_remove_comp (cv_aw : cv) (cv_jump : cv) (cv_off : cv) (cv_k : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 24) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 28) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 30) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 31) (cv_fst cv_p)) (cv.Pair (cv.Num 32) (cv_snd cv_p))
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_p))
                          (cv.Pair (cv_add cv_k (cv.Num 1)) (cv_stack_remove_store_offset cv_aw (cv.Num 5)))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd cv_p))
                              (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_p)))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd cv_p))
                                (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                      (cv.Pair
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Num 0))))))
                        (cv.Num 0)))))))
            (cv_if (cv_lt (cv.Num 29) (cv_fst cv_p))
              (cv.Pair (cv.Num 6)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_snd cv_p)
                            (cv.Pair (cv_snd cv_p) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair cv_k
                                (cv.Pair (cv_add cv_k (cv.Num 1)) (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 1)))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0) (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 0) (cv_snd cv_p))))))))))))
              (cv.Pair (cv.Num 6)
                (cv.Pair
                  (cv.Pair (cv.Num 6)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv_snd cv_p) (cv.Pair cv_k (cv.Pair (cv.Num 0) cv_k)))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv_snd cv_p)
                                (cv.Pair (cv_snd cv_p) (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 1)))))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_snd cv_p)
                            (cv.Pair (cv_snd cv_p) (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))))))
          (cv_if (cv_lt (cv.Num 26) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 27) (cv_fst cv_p))
              (cv.Pair (cv.Num 6)
                (cv.Pair
                  (cv.Pair (cv.Num 6)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_fst (cv_snd cv_p))
                                (cv.Pair (cv_snd (cv_snd cv_p)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_p)))))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd cv_p))
                                (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair (cv.Num 0) cv_k)))))))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Num 0))))))))
              (let cv0 := cv_stack_remove_word_offset cv_aw (cv_snd (cv_snd cv_p));
              cv_if (cv_asm_int_offset_ok cv_off cv0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair cv_k cv0)))))
                (cv.Pair (cv.Num 6)
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair cv_k (cv.Pair (cv.Num 0) cv_k)))))))
                    (cv_stack_remove_stack_load cv_aw (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
            (cv_if (cv_lt (cv.Num 25) (cv_fst cv_p))
              (cv.Pair (cv.Num 6)
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_p)))))))))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair cv_k (cv.Num 0))))))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 1)
                              (cv.Pair cv_k (cv.Pair cv_k (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_p)))))))))))))
              (let cv0 := cv_stack_remove_word_offset cv_aw (cv_snd (cv_snd cv_p));
              cv_if (cv_asm_int_offset_ok cv_off cv0)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Pair cv_k cv0)))))
                (cv_stack_remove_stack_store cv_aw cv_k (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)))))))
        (cv_if (cv_lt (cv.Num 20) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_p)) (cv_stack_remove_stack_free cv_aw cv_k (cv_snd cv_p))
              (cv_stack_remove_stack_alloc cv_aw cv_jump cv_k (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 21) (cv_fst cv_p)) (cv.Pair (cv.Num 22) (cv_snd cv_p))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_p)) (cv.Pair (cv_fst (cv_snd cv_p)) (cv.Num 0))))))))
          (cv_if (cv_lt (cv.Num 18) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p))
              (cv.Pair (cv.Num 20)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 19)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_p))
              (cv.Pair (cv.Num 18)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 16)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))))))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 14) (cv_fst cv_p)) (cv.Pair (cv.Num 15) (cv_snd cv_p))
              (cv.Pair (cv.Num 14) (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p)) (cv.Pair (cv.Num 13) (cv_snd cv_p))
              (cv.Pair (cv.Num 12) (cv_snd cv_p))))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p))
              (cv_stackLang_list_Seq
                (cv.Pair
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                          (cv.Pair (cv_add cv_k (cv.Num 1)) (cv_stack_remove_store_offset cv_aw (cv.Num 5)))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                  (cv.Pair (cv.Num 1) (cv_asm_arch_shift cv_aw))))))))
                      (cv.Pair (cv_stack_remove_copy_loop cv_aw (cv_fst (cv_snd cv_p)) (cv_fst (cv_snd (cv_snd cv_p))))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv_fst (cv_snd cv_p))
                                    (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                      (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Num 1))))))))
                            (cv.Num 0))))))))
              (cv.Pair (cv.Num 10) (cv_snd cv_p)))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
              (cv.Pair (cv.Num 9)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv_snd (cv_snd (cv_snd cv_p))))))
              (cv.Pair (cv.Num 8) (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_snd cv_p))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv.Pair
                        (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_fst (cv_snd cv_p)))
                  (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_snd (cv_snd cv_p))))))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv.Pair (cv.Num 5)
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                    (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                          (cv.Pair (cv.Num 1)
                            (cv.Pair
                              (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0)))))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd cv_p))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                        (cv.Pair (cv_snd (cv_snd (cv_snd cv_p))) (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 2)))))))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p))
              (cv_if (cv_eq (cv_fst (cv_snd cv_p)) (cv.Num 6))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_add cv_k (cv.Num 2))
                          (cv.Pair (cv_snd (cv_snd cv_p)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_p)))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv_snd (cv_snd cv_p))
                        (cv.Pair (cv_add cv_k (cv.Num 1))
                          (cv_stack_remove_store_offset cv_aw (cv_fst (cv_snd cv_p)))))))))
              (cv_if (cv_eq (cv_snd (cv_snd cv_p)) (cv.Num 6))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_fst (cv_snd cv_p))
                          (cv.Pair (cv_add cv_k (cv.Num 2)) (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 2)))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd cv_p))
                        (cv.Pair (cv_add cv_k (cv.Num 1))
                          (cv_stack_remove_store_offset cv_aw (cv_snd (cv_snd cv_p))))))))))
            (cv.Pair (cv.Num 1) (cv_snd cv_p))))))
    (cv_if (cv_lt (cv.Num 0) cv_p) (cv.Num 17) (cv.Num 0))

/- HOL4: ∀cv_aw cv_jump cv_off cv_k cv_v.
    cv_stack_remove_prog_comp cv_aw cv_jump cv_off cv_k cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v)
            (cv$Pair (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_stack_remove_prog_comp (cv_aw : cv) (cv_jump : cv) (cv_off : cv) (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v)
        (cv.Pair (cv_stack_remove_comp cv_aw cv_jump cv_off cv_k (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_y_off cv_y_k cv_y_jump cv_y_aw cv_x_v.
    cv_MAP_prog_comp_1 cv_x_v cv_y_k cv_y_off cv_y_jump cv_y_aw =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_stack_remove_prog_comp cv_y_aw cv_y_jump cv_y_off cv_y_k (cv_fst cv_x_v))
         (cv_MAP_prog_comp_1 (cv_snd cv_x_v) cv_y_k cv_y_off cv_y_jump cv_y_aw)) (cv$Num 0) -/
def cv_MAP_prog_comp_1 (cv_x_v : cv) (cv_y_k : cv) (cv_y_off : cv) (cv_y_jump : cv) (cv_y_aw : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_stack_remove_prog_comp cv_y_aw cv_y_jump cv_y_off cv_y_k (cv_fst cv_x_v))
      (cv_MAP_prog_comp_1 (cv_snd cv_x_v) cv_y_k cv_y_off cv_y_jump cv_y_aw))
    (cv.Num 0)

/- HOL4: ∀cv_y_v0 cv_x_v.
    cv_map_pair_format_var_format_var cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_fst cv_x_v))
         (cv$Pair
            (cv$Pair (cv_word_to_stack_format_var cv_y_v0 (cv_fst (cv_fst cv_x_v)))
               (cv_word_to_stack_format_var cv_y_v0 (cv_snd (cv_fst cv_x_v))))
            (cv_map_pair_format_var_format_var (cv_snd cv_x_v) cv_y_v0)) (cv$Num 0)) (cv$Num 0) -/
def cv_map_pair_format_var_format_var (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_fst cv_x_v))
      (cv.Pair
        (cv.Pair (cv_word_to_stack_format_var cv_y_v0 (cv_fst (cv_fst cv_x_v)))
          (cv_word_to_stack_format_var cv_y_v0 (cv_snd (cv_fst cv_x_v))))
        (cv_map_pair_format_var_format_var (cv_snd cv_x_v) cv_y_v0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_map_pair_DIV2_DIV2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_ispair (cv_fst cv_x_v))
         (cv$Pair (cv$Pair (cv_arithmetic_DIV2 (cv_fst (cv_fst cv_x_v))) (cv_arithmetic_DIV2 (cv_snd (cv_fst cv_x_v))))
            (cv_map_pair_DIV2_DIV2 (cv_snd cv_x_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_map_pair_DIV2_DIV2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_ispair (cv_fst cv_x_v))
      (cv.Pair (cv.Pair (cv_arithmetic_DIV2 (cv_fst (cv_fst cv_x_v))) (cv_arithmetic_DIV2 (cv_snd (cv_fst cv_x_v))))
        (cv_map_pair_DIV2_DIV2 (cv_snd cv_x_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_y_ssa cv_x_v.
    cv_MAP_option_lookup cv_x_v cv_y_ssa =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_alloc_option_lookup cv_y_ssa (cv_fst cv_x_v)) (cv_MAP_option_lookup (cv_snd cv_x_v) cv_y_ssa))
      (cv$Num 0) -/
def cv_MAP_option_lookup (cv_x_v : cv) (cv_y_ssa : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_alloc_option_lookup cv_y_ssa (cv_fst cv_x_v)) (cv_MAP_option_lookup (cv_snd cv_x_v) cv_y_ssa))
    (cv.Num 0)

/- HOL4: ∀cv_y_colour cv_x_v.
    cv_MAP_o_total_colour_SND cv_x_v cv_y_colour =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_alloc_total_colour cv_y_colour (cv_snd (cv_fst cv_x_v)))
         (cv_MAP_o_total_colour_SND (cv_snd cv_x_v) cv_y_colour)) (cv$Num 0) -/
def cv_MAP_o_total_colour_SND (cv_x_v : cv) (cv_y_colour : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_alloc_total_colour cv_y_colour (cv_snd (cv_fst cv_x_v)))
      (cv_MAP_o_total_colour_SND (cv_snd cv_x_v) cv_y_colour))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_o_n2w_ORD_explode cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_mod (cv_fst cv_x_v) (cv$Num 256)) (cv_MAP_o_n2w_ORD_explode (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_o_n2w_ORD_explode (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_mod (cv_fst cv_x_v) (cv.Num 256)) (cv_MAP_o_n2w_ORD_explode (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_m cv_a.
    cv_data_to_word_lookup_mem cv_m cv_a =
    (let cv0 = cv_lookup cv_a cv_m in cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_data_to_word_lookup_mem (cv_m : cv) (cv_a : cv) : cv :=
  let cv0 := cv_lookup cv_a cv_m;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_y_m cv_x_v.
    cv_MAP_lookup_mem cv_x_v cv_y_m =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_data_to_word_lookup_mem cv_y_m (cv_fst cv_x_v)) (cv_MAP_lookup_mem (cv_snd cv_x_v) cv_y_m))
      (cv$Num 0) -/
def cv_MAP_lookup_mem (cv_x_v : cv) (cv_y_m : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_data_to_word_lookup_mem cv_y_m (cv_fst cv_x_v)) (cv_MAP_lookup_mem (cv_snd cv_x_v) cv_y_m)) (cv.Num 0)

/- HOL4: ∀cv_p1 cv_p2.
    cv_stack_rawcall_dest_case cv_p1 cv_p2 =
    cv_if (cv_ispair cv_p1)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p1))
         (cv_if (cv_lt (cv$Num 24) (cv_fst cv_p1)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 20) (cv_fst cv_p1))
               (cv_if (cv_lt (cv$Num 22) (cv_fst cv_p1))
                  (cv_if (cv_lt (cv$Num 23) (cv_fst cv_p1))
                     (cv_if (cv_ispair cv_p2)
                        (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p2)) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p2)) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p2))
                                 (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p2)) (cv$Num 0)
                                    (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p2))
                                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_p2))))) (cv$Num 0)
                                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_p2))))
                                             (cv_if (cv_ispair (cv_fst (cv_snd cv_p2))) (cv$Num 0)
                                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p2)))) (cv$Num 0)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv_snd cv_p1) (cv_snd (cv_fst (cv_snd (cv_snd cv_p2))))))))
                                             (cv$Num 0))) (cv$Num 0))) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_stack_rawcall_dest_case (cv_p1 : cv) (cv_p2 : cv) : cv :=
  cv_if (cv_ispair cv_p1)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p1))
      (cv_if (cv_lt (cv.Num 24) (cv_fst cv_p1)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 20) (cv_fst cv_p1))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_p1))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_p1))
              (cv_if (cv_ispair cv_p2)
                (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p2)) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p2)) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p2))
                      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p2)) (cv.Num 0)
                        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p2))
                          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_p2))))) (cv.Num 0)
                            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_p2))))
                              (cv_if (cv_ispair (cv_fst (cv_snd cv_p2))) (cv.Num 0)
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p2)))) (cv.Num 0)
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv_snd cv_p1) (cv_snd (cv_fst (cv_snd (cv_snd cv_p2))))))))
                              (cv.Num 0)))
                          (cv.Num 0)))
                      (cv.Num 0))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_p1 cv_p2 cv_i cv_default.
    cv_stack_rawcall_comp_seq cv_p1 cv_p2 cv_i cv_default =
    (let
       cv0 = cv_stack_rawcall_dest_case cv_p1 cv_p2
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (let
               cv1 = cv_lookup (cv_snd (cv_snd cv0)) cv_i
             in
               cv_if (cv_ispair cv1)
                 (cv_if (cv_eq (cv_snd cv1) (cv_fst (cv_snd cv0))) (cv$Pair (cv$Num 22) (cv_snd (cv_snd cv0)))
                    (cv_if (cv_lt (cv_snd cv1) (cv_fst (cv_snd cv0)))
                       (cv$Pair (cv$Num 6)
                          (cv$Pair (cv$Pair (cv$Num 24) (cv_sub (cv_fst (cv_snd cv0)) (cv_snd cv1)))
                             (cv$Pair (cv$Num 22) (cv_snd (cv_snd cv0)))))
                       (cv$Pair (cv$Num 6)
                          (cv$Pair (cv$Num 17)
                             (cv$Pair (cv$Num 6)
                                (cv$Pair (cv$Pair (cv$Num 23) (cv_sub (cv_snd cv1) (cv_fst (cv_snd cv0))))
                                   (cv$Pair (cv$Num 22) (cv_snd (cv_snd cv0))))))))) cv_default) (cv$Num 0)) cv_default) -/
def cv_stack_rawcall_comp_seq (cv_p1 : cv) (cv_p2 : cv) (cv_i : cv) (cv_default : cv) : cv :=
  let cv0 := cv_stack_rawcall_dest_case cv_p1 cv_p2;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (let cv1 := cv_lookup (cv_snd (cv_snd cv0)) cv_i;
      cv_if (cv_ispair cv1)
        (cv_if (cv_eq (cv_snd cv1) (cv_fst (cv_snd cv0))) (cv.Pair (cv.Num 22) (cv_snd (cv_snd cv0)))
          (cv_if (cv_lt (cv_snd cv1) (cv_fst (cv_snd cv0)))
            (cv.Pair (cv.Num 6)
              (cv.Pair (cv.Pair (cv.Num 24) (cv_sub (cv_fst (cv_snd cv0)) (cv_snd cv1)))
                (cv.Pair (cv.Num 22) (cv_snd (cv_snd cv0)))))
            (cv.Pair (cv.Num 6)
              (cv.Pair (cv.Num 17)
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv.Pair (cv.Num 23) (cv_sub (cv_snd cv1) (cv_fst (cv_snd cv0))))
                    (cv.Pair (cv.Num 22) (cv_snd (cv_snd cv0)))))))))
        cv_default)
      (cv.Num 0))
    cv_default

/- HOL4: ∀cv_p cv_i.
    cv_stack_rawcall_comp cv_i cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) cv_p
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p)) cv_p
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p)) cv_p
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p)) cv_p
                     (cv$Pair (cv$Num 8) (cv_stack_rawcall_comp cv_i (cv_snd cv_p))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
                     (cv$Pair (cv$Num 7)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv$Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                    (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
                     (cv_stack_rawcall_comp_seq (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)) cv_i
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd cv_p)))
                              (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd cv_p)))))))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst cv_p))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair
                                                      (cv_stack_rawcall_comp cv_i
                                                         (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair
                                                         (cv_stack_rawcall_comp cv_i
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                                          (cv$Num 0)) (cv$Num 0))
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair
                                                (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv$Num 0))))) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0)) cv_p) cv_p)) cv_p))) cv_p -/
def cv_stack_rawcall_comp (cv_i : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) cv_p
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p)) cv_p
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p)) cv_p
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p)) cv_p
              (cv.Pair (cv.Num 8) (cv_stack_rawcall_comp cv_i (cv_snd cv_p))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
              (cv.Pair (cv.Num 7)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv.Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                        (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))))))
              (cv_stack_rawcall_comp_seq (cv_fst (cv_snd cv_p)) (cv_snd (cv_snd cv_p)) cv_i
                (cv.Pair (cv.Num 6)
                  (cv.Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd cv_p)))
                    (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd cv_p)))))))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_p))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_p))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                            (cv.Pair (cv.Num 5)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair
                                      (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Pair (cv.Num 5)
                          (cv.Pair
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd (cv_fst (cv_snd cv_p)))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p))) (cv.Num 0)))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                cv_p)
              cv_p))
          cv_p)))
    cv_p

/- HOL4: ∀cv_i cv_p.
    cv_stack_rawcall_comp_top cv_i cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 5) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd cv_p)))
                           (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd cv_p)))))) (cv_stack_rawcall_comp cv_i cv_p))
               (cv_stack_rawcall_comp cv_i cv_p)))) (cv_stack_rawcall_comp cv_i cv_p) -/
def cv_stack_rawcall_comp_top (cv_i : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 5) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p)) (cv_stack_rawcall_comp cv_i cv_p)
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv_stack_rawcall_comp cv_i (cv_fst (cv_snd cv_p)))
                  (cv_stack_rawcall_comp cv_i (cv_snd (cv_snd cv_p))))))
            (cv_stack_rawcall_comp cv_i cv_p))
          (cv_stack_rawcall_comp cv_i cv_p))))
    (cv_stack_rawcall_comp cv_i cv_p)

/- HOL4: ∀cv_y_v cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair'' cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv$Pair (cv_fst (cv_fst cv_x_v))
                  (cv$Pair (cv_stack_rawcall_comp_top cv_y_v (cv_fst (cv_snd (cv_fst cv_x_v))))
                     (cv_snd (cv_snd (cv_fst cv_x_v))))) (cv$Num 0)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_pair'' (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair'' (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair (cv_fst (cv_fst cv_x_v))
            (cv.Pair (cv_stack_rawcall_comp_top cv_y_v (cv_fst (cv_snd (cv_fst cv_x_v))))
              (cv_snd (cv_snd (cv_fst cv_x_v)))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair'' (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: ∀cv_y_bits cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_Num_ cv_x_v cv_y_bits =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_abs (cv_int_mod (cv_snd (cv_fst cv_x_v)) (cv_exp (cv$Num 2) cv_y_bits)))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_Num_ (cv_snd cv_x_v) cv_y_bits)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_Num_ (cv_x_v : cv) (cv_y_bits : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_abs (cv_int_mod (cv_snd (cv_fst cv_x_v)) (cv_exp (cv.Num 2) cv_y_bits)))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_Num_ (cv_snd cv_x_v) cv_y_bits))
    (cv.Num 0)

/- HOL4: ∀cv_y_y_v0 cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___op cv_x_v cv_y_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_word_alloc_option_lookup cv_y_y_v0 (cv_fst (cv_fst cv_x_v))) (cv_snd (cv_fst cv_x_v)))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam___op (cv_snd cv_x_v) cv_y_y_v0)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___op (cv_x_v : cv) (cv_y_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv_word_alloc_option_lookup cv_y_y_v0 (cv_fst (cv_fst cv_x_v))) (cv_snd (cv_fst cv_x_v))) (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___op (cv_snd cv_x_v) cv_y_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_y_v0 cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam____' cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair cv_y_v0 (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam____' (cv_snd cv_x_v) cv_y_v0)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam____' (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv.Pair cv_y_v0 (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v))))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam____' (cv_snd cv_x_v) cv_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_y_k cv_y_f cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_____' cv_x_v cv_y_k cv_y_f =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_sub (cv_sub cv_y_f (cv$Num 1)) (cv_sub (cv_div (cv_fst (cv_fst cv_x_v)) (cv$Num 2)) cv_y_k)) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_____' (cv_snd cv_x_v) cv_y_k cv_y_f)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_____' (cv_x_v : cv) (cv_y_k : cv) (cv_y_f : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_sub (cv_sub cv_y_f (cv.Num 1)) (cv_sub (cv_div (cv_fst (cv_fst cv_x_v)) (cv.Num 2)) cv_y_k)) (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_____' (cv_snd cv_x_v) cv_y_k cv_y_f))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_map_lam_one cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv_map_lam_one (cv_fst (cv_snd cv_x_v)))
                  (cv$Pair (cv$Num 0) (cv_map_lam_one (cv_snd (cv_snd (cv_snd cv_x_v)))))))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_map_lam_one (cv_fst (cv_snd cv_x_v))) (cv_map_lam_one (cv_snd (cv_snd cv_x_v))))))
         (cv$Pair (cv$Num 1) (cv$Num 0))) (cv$Num 0) -/
def cv_map_lam_one (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 3)
          (cv.Pair (cv_map_lam_one (cv_fst (cv_snd cv_x_v)))
            (cv.Pair (cv.Num 0) (cv_map_lam_one (cv_snd (cv_snd (cv_snd cv_x_v)))))))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_map_lam_one (cv_fst (cv_snd cv_x_v))) (cv_map_lam_one (cv_snd (cv_snd cv_x_v))))))
      (cv.Pair (cv.Num 1) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_y_tgt_ssa cv_y_cur_ssa cv_x_v.
    cv_MAP_lam_LET_lam_option_CASE_NI cv_x_v cv_y_cur_ssa cv_y_tgt_ssa =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (let
            cv0 = cv_lookup (cv_fst cv_x_v) cv_y_cur_ssa
          in
            cv_if (cv_ispair cv0)
              (cv$Pair (cv$Pair (cv_word_alloc_option_lookup cv_y_tgt_ssa (cv_fst cv_x_v)) (cv_snd cv0)) (cv$Num 0))
              (cv$Num 0)) (cv_MAP_lam_LET_lam_option_CASE_NI (cv_snd cv_x_v) cv_y_cur_ssa cv_y_tgt_ssa)) (cv$Num 0) -/
def cv_MAP_lam_LET_lam_option_CASE_NI (cv_x_v : cv) (cv_y_cur_ssa : cv) (cv_y_tgt_ssa : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (let cv0 := cv_lookup (cv_fst cv_x_v) cv_y_cur_ssa;
      cv_if (cv_ispair cv0)
        (cv.Pair (cv.Pair (cv_word_alloc_option_lookup cv_y_tgt_ssa (cv_fst cv_x_v)) (cv_snd cv0)) (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_LET_lam_option_CASE_NI (cv_snd cv_x_v) cv_y_cur_ssa cv_y_tgt_ssa))
    (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_alloc_fake_move cv_v = cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair cv_v (cv$Num 0))) -/
def cv_word_alloc_fake_move (cv_v : cv) : cv :=
  cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair cv_v (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_fake_move cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_word_alloc_fake_move (cv_fst cv_x_v)) (cv_MAP_lam_fake_move (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_lam_fake_move (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_word_alloc_fake_move (cv_fst cv_x_v)) (cv_MAP_lam_fake_move (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam___F cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_x_v)) (cv_MAP_lam___F (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam___F (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_x_v)) (cv_MAP_lam___F (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_y_v cv_x_v.
    cv_MAP_get_coalescecost cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_alloc_get_coalescecost cv_y_v (cv_fst cv_x_v)) (cv_MAP_get_coalescecost (cv_snd cv_x_v) cv_y_v))
      (cv$Num 0) -/
def cv_MAP_get_coalescecost (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_alloc_get_coalescecost cv_y_v (cv_fst cv_x_v)) (cv_MAP_get_coalescecost (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_Const cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv$Num 0) (cv_fst cv_x_v)) (cv_MAP_Const (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_Const (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv.Num 0) (cv_fst cv_x_v)) (cv_MAP_Const (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP___bits_of_num_Num_int_not cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_sub (cv$Num 1) (cv_fst cv_x_v)) (cv_MAP___bits_of_num_Num_int_not (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP___bits_of_num_Num_int_not (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_sub (cv.Num 1) (cv_fst cv_x_v)) (cv_MAP___bits_of_num_Num_int_not (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_y_v cv_x_v cv_x_i.
    cv_genlist_0_lam_IN_LIST_TO_SET cv_x_v cv_y_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_list_mem cv_x_i cv_y_v) (cv_genlist_0_lam_IN_LIST_TO_SET cv0 cv_y_v (cv_add cv_x_i (cv$Num 1))))
      (cv$Num 0) -/
def cv_genlist_0_lam_IN_LIST_TO_SET (cv_x_v : cv) (cv_y_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_list_mem cv_x_i cv_y_v) (cv_genlist_0_lam_IN_LIST_TO_SET cv0 cv_y_v (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam___2___1_LENGTH cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_mul (cv$Num 2) (cv_add cv_x_i (cv$Num 1)))
           (cv_genlist_0_lam___2___1_LENGTH cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam___2___1_LENGTH (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_mul (cv.Num 2) (cv_add cv_x_i (cv.Num 1)))
      (cv_genlist_0_lam___2___1_LENGTH cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_Seq_Skip_MAP_lam_fake_mo cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv_x_v) (cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv_x_v) (cv_FOLDR_Seq_Skip_MAP_lam_fake_mo (cv_snd cv_x_v) cv_x_e))) cv_x_e

/- HOL4: ∀cv_v0 cv_v.
    cv_bits_xor cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_xor (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair
                                (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0)))))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (let
                        cv1 =
                          cv_bits_xor (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_snd cv0))))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_xor (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_fst cv0)) (cv_fst (cv_fst (cv_snd cv0)))))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))))
                  (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) -/
def cv_bits_xor : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_fst (cv_fst cv0))) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_xor (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0)))))
                    (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else
              let cv1 :=
                cv_bits_xor (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_snd cv0)))) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
          else cv.Num 0
        else
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_xor (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_fst cv0)) (cv_fst (cv_fst (cv_snd cv0))))) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else cv.Pair (cv.Num 0) (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))))
          else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v w => sizeOf v + sizeOf w
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_n.
    cv_int_bitwise_bits_of_num cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv$Pair (cv_mod cv_n (cv$Num 2)) (cv_int_bitwise_bits_of_num (cv_div cv_n (cv$Num 2)))) (cv$Num 0) -/
def cv_int_bitwise_bits_of_num (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n) (cv.Pair (cv_mod cv_n (cv.Num 2)) (cv_int_bitwise_bits_of_num (cv_div cv_n (cv.Num 2))))
    (cv.Num 0)

/- HOL4: ∀cv_i. cv_int_bitwise_int_not cv_i = cv_int_add (cv_int_add (cv$Num 0) (cv_int_neg cv_i)) (cv_int_neg (cv$Num 1)) -/
def cv_int_bitwise_int_not (cv_i : cv) : cv :=
  cv_int_add (cv_int_add (cv.Num 0) (cv_int_neg cv_i)) (cv_int_neg (cv.Num 1))

/- HOL4: ∀cv_i.
    cv_int_bitwise_bits_of_int cv_i =
    cv_if (cv_int_lt cv_i (cv$Num 0))
      (cv$Pair (cv_MAP___bits_of_num_Num_int_not (cv_int_bitwise_bits_of_num (cv_abs (cv_int_bitwise_int_not cv_i))))
         (cv$Num 1)) (cv$Pair (cv_int_bitwise_bits_of_num (cv_abs cv_i)) (cv$Num 0)) -/
def cv_int_bitwise_bits_of_int (cv_i : cv) : cv :=
  cv_if (cv_int_lt cv_i (cv.Num 0))
    (cv.Pair (cv_MAP___bits_of_num_Num_int_not (cv_int_bitwise_bits_of_num (cv_abs (cv_int_bitwise_int_not cv_i))))
      (cv.Num 1))
    (cv.Pair (cv_int_bitwise_bits_of_num (cv_abs cv_i)) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_int_bitwise_num_of_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_fst cv_v) (cv_add (cv$Num 1) (cv_mul (cv$Num 2) (cv_int_bitwise_num_of_bits (cv_snd cv_v))))
         (cv_mul (cv$Num 2) (cv_int_bitwise_num_of_bits (cv_snd cv_v)))) (cv$Num 0) -/
def cv_int_bitwise_num_of_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_fst cv_v) (cv_add (cv.Num 1) (cv_mul (cv.Num 2) (cv_int_bitwise_num_of_bits (cv_snd cv_v))))
      (cv_mul (cv.Num 2) (cv_int_bitwise_num_of_bits (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_int_bitwise_int_of_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_snd cv_v)
         (cv_int_bitwise_int_not (cv_int_bitwise_num_of_bits (cv_MAP___bits_of_num_Num_int_not (cv_fst cv_v))))
         (cv_int_bitwise_num_of_bits (cv_fst cv_v))) (cv$Num 0) -/
def cv_int_bitwise_int_of_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_snd cv_v)
      (cv_int_bitwise_int_not (cv_int_bitwise_num_of_bits (cv_MAP___bits_of_num_Num_int_not (cv_fst cv_v))))
      (cv_int_bitwise_num_of_bits (cv_fst cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x cv_x0.
    cv_int_bitwise_int_xor cv_x cv_x0 =
    cv_int_bitwise_int_of_bits (cv_bits_xor (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0)) -/
def cv_int_bitwise_int_xor (cv_x : cv) (cv_x0 : cv) : cv :=
  cv_int_bitwise_int_of_bits (cv_bits_xor (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_int_xor_int_of_num_0 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_int_bitwise_int_xor (cv_fst cv_x_v) (cv_FOLDR_int_xor_int_of_num_0 (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_int_xor_int_of_num_0 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_int_bitwise_int_xor (cv_fst cv_x_v) (cv_FOLDR_int_xor_int_of_num_0 (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_v0 cv_v.
    cv_bits_or cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_or (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv$Num 1) (cv_fst (cv_fst (cv_snd cv0))))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (let
                        cv1 =
                          cv_bits_or (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv$Num 1) (cv_snd (cv_snd cv0)))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_or (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_snd (cv_fst cv0)) (cv$Num 1) (cv_fst (cv_fst (cv_snd cv0))))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv_if (cv_snd (cv_fst cv0)) (cv$Num 1) (cv_snd (cv_snd cv0))))) (cv$Num 0)))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_bits_or : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_fst (cv_fst cv0))) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_or (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv.Num 1) (cv_fst (cv_fst (cv_snd cv0)))) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else
              let cv1 :=
                cv_bits_or (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv.Num 1) (cv_snd (cv_snd cv0))) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
          else cv.Num 0
        else
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_or (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv_if (cv_snd (cv_fst cv0)) (cv.Num 1) (cv_fst (cv_fst (cv_snd cv0)))) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else cv.Pair (cv.Num 0) (cv_if (cv_snd (cv_fst cv0)) (cv.Num 1) (cv_snd (cv_snd cv0)))
          else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v w => sizeOf v + sizeOf w
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x cv_x0.
    cv_int_bitwise_int_or cv_x cv_x0 =
    cv_int_bitwise_int_of_bits (cv_bits_or (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0)) -/
def cv_int_bitwise_int_or (cv_x : cv) (cv_x0 : cv) : cv :=
  cv_int_bitwise_int_of_bits (cv_bits_or (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_int_or_int_of_num_0 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_int_bitwise_int_or (cv_fst cv_x_v) (cv_FOLDR_int_or_int_of_num_0 (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_int_or_int_of_num_0 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_int_bitwise_int_or (cv_fst cv_x_v) (cv_FOLDR_int_or_int_of_num_0 (cv_snd cv_x_v) cv_x_e))
    cv_x_e

/- HOL4: ∀cv_v0 cv_v.
    cv_bits_and cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_and (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))) (cv$Num 0))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (let
                        cv1 =
                          cv_bits_and (cv$Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_snd cv0)) (cv$Num 0))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                     (let
                        cv1 =
                          cv_bits_and (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv0)))
                            (cv$Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)))
                      in
                        cv_if (cv_ispair cv1)
                          (cv$Pair
                             (cv$Pair (cv_if (cv_snd (cv_fst cv0)) (cv_fst (cv_fst (cv_snd cv0))) (cv$Num 0))
                                (cv_fst cv1)) (cv_snd cv1)) (cv$Num 0))
                     (cv$Pair (cv$Num 0) (cv_if (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)) (cv$Num 0)))) (cv$Num 0)))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_bits_and : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    if h : c2b (cv_ispair cv0) then
      if h : c2b (cv_ispair (cv_fst cv0)) then
        if h : c2b (cv_ispair (cv_fst (cv_fst cv0))) then
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_and (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair
                  (cv.Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else
              let cv1 :=
                cv_bits_and (cv.Pair (cv_snd (cv_fst (cv_fst cv0))) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv_if (cv_fst (cv_fst (cv_fst cv0))) (cv_snd (cv_snd cv0)) (cv.Num 0)) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
          else cv.Num 0
        else
          if h : c2b (cv_ispair (cv_snd cv0)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv0))) then
              let cv1 :=
                cv_bits_and (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_snd (cv_fst (cv_snd cv0))) (cv_snd (cv_snd cv0)));
              cv_if (cv_ispair cv1)
                (cv.Pair (cv.Pair (cv_if (cv_snd (cv_fst cv0)) (cv_fst (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv_fst cv1))
                  (cv_snd cv1))
                (cv.Num 0)
            else cv.Pair (cv.Num 0) (cv_if (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)) (cv.Num 0))
          else cv.Num 0
      else cv.Num 0
    else cv.Num 0
  termination_by v w => sizeOf v + sizeOf w
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x cv_x0.
    cv_int_bitwise_int_and cv_x cv_x0 =
    cv_int_bitwise_int_of_bits (cv_bits_and (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0)) -/
def cv_int_bitwise_int_and (cv_x : cv) (cv_x0 : cv) : cv :=
  cv_int_bitwise_int_of_bits (cv_bits_and (cv_int_bitwise_bits_of_int cv_x) (cv_int_bitwise_bits_of_int cv_x0))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_int_and_int_neg_int_of_n cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_int_bitwise_int_and (cv_fst cv_x_v) (cv_FOLDR_int_and_int_neg_int_of_n (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_int_and_int_neg_int_of_n (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_int_bitwise_int_and (cv_fst cv_x_v) (cv_FOLDR_int_and_int_neg_int_of_n (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_int_add_int_of_num_0 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v) (cv_int_add (cv_fst cv_x_v) (cv_FOLDR_int_add_int_of_num_0 (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_int_add_int_of_num_0 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_int_add (cv_fst cv_x_v) (cv_FOLDR_int_add_int_of_num_0 (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_delete_MAP_FST cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v) (cv_delete (cv_fst cv_x_v) (cv_FOLDR_delete_MAP_FST (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_delete_MAP_FST (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_delete (cv_fst cv_x_v) (cv_FOLDR_delete_MAP_FST (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_delete_filter_v_is_gc_co cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v) (cv_delete (cv_fst cv_x_v) (cv_FOLDR_delete_filter_v_is_gc_co (cv_snd cv_x_v) cv_x_e))
      cv_x_e -/
def cv_FOLDR_delete_filter_v_is_gc_co (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_delete (cv_fst cv_x_v) (cv_FOLDR_delete_filter_v_is_gc_co (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_x cv_t.
    cv_word_alloc_add1_rhs_reg cv_x cv_t =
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
                                 (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 1))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) cv_t) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0))
         (cv_insert cv_x (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))))
            cv_t)) -/
def cv_word_alloc_add1_rhs_reg (cv_x : cv) (cv_t : cv) : cv :=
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
                    (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv.Num 1))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
              cv_t)
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_insert cv_x (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))))) cv_t)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_add1_rhs_reg_MAP_SND cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_word_alloc_add1_rhs_reg (cv_fst cv_x_v) (cv_FOLDR_add1_rhs_reg_MAP_SND (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_add1_rhs_reg_MAP_SND (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_word_alloc_add1_rhs_reg (cv_fst cv_x_v) (cv_FOLDR_add1_rhs_reg_MAP_SND (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_x cv_t.
    cv_word_alloc_add1_lhs_reg cv_x cv_t =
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
                           (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) cv_t) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) (cv$Num 0))
         (cv_insert cv_x (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))
            cv_t)) -/
def cv_word_alloc_add1_lhs_reg (cv_x : cv) (cv_t : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_t;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
            (cv_insert cv_x
              (cv.Pair (cv_fst (cv_snd cv0))
                (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
              cv_t)
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv_insert cv_x (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))) cv_t)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_add1_lhs_reg_FOLDR_add1_ cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_word_alloc_add1_lhs_reg (cv_fst cv_x_v) (cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (cv_snd cv_x_v) cv_x_e)) cv_x_e -/
def cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_word_alloc_add1_lhs_reg (cv_fst cv_x_v) (cv_FOLDR_add1_lhs_reg_FOLDR_add1_ (cv_snd cv_x_v) cv_x_e)) cv_x_e

/- HOL4: ∀cv_c. cv_word_simp_is_gc_const cv_c = cv_eq (cv_int_bitwise_int_and cv_c (cv$Num 1)) (cv$Num 0) -/
def cv_word_simp_is_gc_const (cv_c : cv) : cv := cv_eq (cv_int_bitwise_int_and cv_c (cv.Num 1)) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_filter_v_is_gc_const cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv_if (cv_word_simp_is_gc_const (cv_fst (cv_snd (cv_snd cv_x_v))))
               (cv_mk_BS (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v))) (cv_fst (cv_snd (cv_snd cv_x_v)))
                  (cv_filter_v_is_gc_const (cv_snd (cv_snd (cv_snd cv_x_v)))))
               (cv_mk_BN (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v)))
                  (cv_filter_v_is_gc_const (cv_snd (cv_snd (cv_snd cv_x_v))))))
            (cv_mk_BN (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v)))
               (cv_filter_v_is_gc_const (cv_snd (cv_snd cv_x_v)))))
         (cv_if (cv_word_simp_is_gc_const (cv_snd cv_x_v)) (cv$Pair (cv$Num 1) (cv_snd cv_x_v)) (cv$Num 0))) (cv$Num 0) -/
def cv_filter_v_is_gc_const (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv_if (cv_word_simp_is_gc_const (cv_fst (cv_snd (cv_snd cv_x_v))))
          (cv_mk_BS (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v))) (cv_fst (cv_snd (cv_snd cv_x_v)))
            (cv_filter_v_is_gc_const (cv_snd (cv_snd (cv_snd cv_x_v)))))
          (cv_mk_BN (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v)))
            (cv_filter_v_is_gc_const (cv_snd (cv_snd (cv_snd cv_x_v))))))
        (cv_mk_BN (cv_filter_v_is_gc_const (cv_fst (cv_snd cv_x_v)))
          (cv_filter_v_is_gc_const (cv_snd (cv_snd cv_x_v)))))
      (cv_if (cv_word_simp_is_gc_const (cv_snd cv_x_v)) (cv.Pair (cv.Num 1) (cv_snd cv_x_v)) (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_y_live cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam__' cv_x_v cv_y_live =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_eq (cv_lookup (cv_fst (cv_fst cv_x_v)) cv_y_live) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd cv_x_v) cv_y_live))
         (cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd cv_x_v) cv_y_live)) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam__' (cv_x_v : cv) (cv_y_live : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_eq (cv_lookup (cv_fst (cv_fst cv_x_v)) cv_y_live) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd cv_x_v) cv_y_live))
      (cv_FILTER_lam_pair_CASE_lam_lam__' (cv_snd cv_x_v) cv_y_live))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam___2' cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_snd cv_x_v)))
         (cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v))))
        (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_snd cv_x_v)))
      (cv_FILTER_lam_pair_CASE_lam_lam___2' (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_y_v cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam___1' cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_sub (cv$Num 1) (cv_list_mem (cv_fst (cv_fst cv_x_v)) cv_y_v)) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_snd cv_x_v) cv_y_v))
         (cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_sub (cv.Num 1) (cv_list_mem (cv_fst (cv_fst cv_x_v)) cv_y_v)) (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_snd cv_x_v) cv_y_v))
      (cv_FILTER_lam_pair_CASE_lam_lam___1' (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: ∀cv_y_v1 cv_x_v.
    cv_FILTER_lam_IN_LIST_TO_SET cv_x_v cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_list_mem (cv_fst cv_x_v) cv_y_v1)
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v1))
         (cv_FILTER_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v1)) (cv$Num 0) -/
def cv_FILTER_lam_IN_LIST_TO_SET (cv_x_v : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_list_mem (cv_fst cv_x_v) cv_y_v1)
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v1))
      (cv_FILTER_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v1))
    (cv.Num 0)

/- HOL4: ∀cv_y_ssa cv_x_v.
    cv_FILTER_lam___lookup_NONE cv_x_v cv_y_ssa =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_eq (cv_lookup (cv_fst cv_x_v) cv_y_ssa) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam___lookup_NONE (cv_snd cv_x_v) cv_y_ssa))
         (cv_FILTER_lam___lookup_NONE (cv_snd cv_x_v) cv_y_ssa)) (cv$Num 0) -/
def cv_FILTER_lam___lookup_NONE (cv_x_v : cv) (cv_y_ssa : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_eq (cv_lookup (cv_fst cv_x_v) cv_y_ssa) (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam___lookup_NONE (cv_snd cv_x_v) cv_y_ssa))
      (cv_FILTER_lam___lookup_NONE (cv_snd cv_x_v) cv_y_ssa))
    (cv.Num 0)

/- HOL4: ∀cv_y_v1 cv_x_v.
    cv_FILTER_lam____ cv_x_v cv_y_v1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_sub (cv$Num 1) (cv_eq cv_y_v1 (cv_fst cv_x_v)))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam____ (cv_snd cv_x_v) cv_y_v1))
         (cv_FILTER_lam____ (cv_snd cv_x_v) cv_y_v1)) (cv$Num 0) -/
def cv_FILTER_lam____ (cv_x_v : cv) (cv_y_v1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_sub (cv.Num 1) (cv_eq cv_y_v1 (cv_fst cv_x_v)))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam____ (cv_snd cv_x_v) cv_y_v1)) (cv_FILTER_lam____ (cv_snd cv_x_v) cv_y_v1))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_y_v0.
    cv_EVERY_lam_pair_CASE_lam_lam___ cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_sub (cv$Num 1)
               (cv_eq (cv_word_alloc_total_colour cv_y_v0 (cv_fst (cv_fst cv_x_v)))
                  (cv_word_alloc_total_colour cv_y_v0 (cv_snd (cv_fst cv_x_v))))) (cv$Num 0))
         (cv_EVERY_lam_pair_CASE_lam_lam___ (cv_snd cv_x_v) cv_y_v0) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam_pair_CASE_lam_lam___ (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_sub (cv.Num 1)
          (cv_eq (cv_word_alloc_total_colour cv_y_v0 (cv_fst (cv_fst cv_x_v)))
            (cv_word_alloc_total_colour cv_y_v0 (cv_snd (cv_fst cv_x_v)))))
        (cv.Num 0))
      (cv_EVERY_lam_pair_CASE_lam_lam___ (cv_snd cv_x_v) cv_y_v0) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀x_v x_r y_kf y_v0 y_v2.
    wRegWrite2_lam_wRegWrite1_lam_ x_v x_r y_kf y_v0 y_v2 =
    wRegWrite2 (λv4. wRegWrite1 (λv5. Inst (FP (FPMovToReg v5 v4 y_v2))) y_v0 y_kf) x_r x_v -/
def wRegWrite2_lam_wRegWrite1_lam_ (x_v : Nat × Nat × Nat) (x_r : Nat) (y_kf : Nat × Nat × Nat) (y_v0 : Nat) (y_v2 : Nat) : stackLang.prog :=
  wRegWrite2 (fun v4 => wRegWrite1 (fun v5 => Inst (FP (FPMovToReg v5 v4 y_v2))) y_v0 y_kf) x_r x_v

/- HOL4: ∀x_v x_r y_v1' y_v1''.
    wRegWrite1_lam_Inst_Mem_Load_A x_v x_r y_v1' y_v1'' =
    wRegWrite1 (λv8. Inst (Mem Load v8 (Addr y_v1'' y_v1'))) x_r x_v -/
def wRegWrite1_lam_Inst_Mem_Load_A (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1' : Int) (y_v1'' : Nat) : stackLang.prog :=
  wRegWrite1 (fun v8 => Inst (Mem Load v8 (Addr y_v1'' y_v1'))) x_r x_v

/- HOL4: ∀x_v x_r y_v1' y_v1''.
    wRegWrite1_lam_Inst_Mem_Load8_ x_v x_r y_v1' y_v1'' =
    wRegWrite1 (λv8. Inst (Mem Load8 v8 (Addr y_v1'' y_v1'))) x_r x_v -/
def wRegWrite1_lam_Inst_Mem_Load8_ (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1' : Int) (y_v1'' : Nat) : stackLang.prog :=
  wRegWrite1 (fun v8 => Inst (Mem Load8 v8 (Addr y_v1'' y_v1'))) x_r x_v

/- HOL4: ∀x_v x_r y_v1' y_v1''.
    wRegWrite1_lam_Inst_Mem_Load32 x_v x_r y_v1' y_v1'' =
    wRegWrite1 (λv8. Inst (Mem Load32 v8 (Addr y_v1'' y_v1'))) x_r x_v -/
def wRegWrite1_lam_Inst_Mem_Load32 (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1' : Int) (y_v1'' : Nat) : stackLang.prog :=
  wRegWrite1 (fun v8 => Inst (Mem Load32 v8 (Addr y_v1'' y_v1'))) x_r x_v

/- HOL4: ∀x_v x_r y_v2.
    wRegWrite1_lam_Inst_FP_FPMovTo x_v x_r y_v2 = wRegWrite1 (λv4. Inst (FP (FPMovToReg v4 0 y_v2))) x_r x_v -/
def wRegWrite1_lam_Inst_FP_FPMovTo (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v4 => Inst (FP (FPMovToReg v4 0 y_v2))) x_r x_v

/- HOL4: ∀x_v x_r y_y_v2 y_v.
    wRegWrite1_lam_Inst_FP_FPMovTo_2 x_v x_r y_y_v2 y_v = wRegWrite1 (λv5. Inst (FP (FPMovToReg v5 y_v y_y_v2))) x_r x_v -/
def wRegWrite1_lam_Inst_FP_FPMovTo_2 (x_v : Nat × Nat × Nat) (x_r : Nat) (y_y_v2 : Nat) (y_v : Nat) : stackLang.prog :=
  wRegWrite1 (fun v5 => Inst (FP (FPMovToReg v5 y_v y_y_v2))) x_r x_v

/- HOL4: ∀x_v x_r y_v2 y_v1.
    wRegWrite1_lam_Inst_FP_FPLessE x_v x_r y_v2 y_v1 = wRegWrite1 (λv4. Inst (FP (FPLessEqual v4 y_v1 y_v2))) x_r x_v -/
def wRegWrite1_lam_Inst_FP_FPLessE (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v4 => Inst (FP (FPLessEqual v4 y_v1 y_v2))) x_r x_v

/- HOL4: ∀x_v x_r y_v2 y_v1.
    wRegWrite1_lam_Inst_FP_FPLess x_v x_r y_v2 y_v1 = wRegWrite1 (λv4. Inst (FP (FPLess v4 y_v1 y_v2))) x_r x_v -/
def wRegWrite1_lam_Inst_FP_FPLess (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v4 => Inst (FP (FPLess v4 y_v1 y_v2))) x_r x_v

/- HOL4: ∀x_v x_r y_v2 y_v1.
    wRegWrite1_lam_Inst_FP_FPEqual x_v x_r y_v2 y_v1 = wRegWrite1 (λv4. Inst (FP (FPEqual v4 y_v1 y_v2))) x_r x_v -/
def wRegWrite1_lam_Inst_FP_FPEqual (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v2 : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v4 => Inst (FP (FPEqual v4 y_v1 y_v2))) x_r x_v

/- HOL4: ∀x_v x_r y_v1. wRegWrite1_lam_Inst_Const x_v x_r y_v1 = wRegWrite1 (λv2. const_inst v2 y_v1) x_r x_v -/
def wRegWrite1_lam_Inst_Const (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1 : Int) : stackLang.prog :=
  wRegWrite1 (fun v2 => Inst (asm.Const v2 y_v1)) x_r x_v

/- HOL4: ∀x_v x_r y_v3 y_v1' y_v1.
    wRegWrite1_lam_Inst_Arith_SubO x_v x_r y_v3 y_v1' y_v1 =
    wRegWrite1 (λv11. Inst (Arith (SubOverflow v11 y_v1 y_v1' y_v3))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_SubO (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v1' : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v11 => Inst (Arith (SubOverflow v11 y_v1 y_v1' y_v3))) x_r x_v

/- HOL4: ∀x_v x_r y_v1'' y_v1' y_v0.
    wRegWrite1_lam_Inst_Arith_Shif x_v x_r y_v1'' y_v1' y_v0 =
    wRegWrite1 (λv12. Inst (Arith (Shift y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_Shif (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1'' : Nat) (y_v1' : Nat) (y_v0 : shift) : stackLang.prog :=
  wRegWrite1 (fun v12 => Inst (Arith (Shift y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v

/- HOL4: ∀x_v x_r y_v0' y_v1' y_v0.
    wRegWrite1_lam_Inst_Arith_Shif_2 x_v x_r y_v0' y_v1' y_v0 =
    wRegWrite1 (λv9. Inst (Arith (Shift y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_Shif_2 (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v0' : Int) (y_v1' : Nat) (y_v0 : shift) : stackLang.prog :=
  wRegWrite1 (fun v9 => Inst (Arith (Shift y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v

/- HOL4: ∀x_v x_r y_v3 y_v1' y_v1.
    wRegWrite1_lam_Inst_Arith_IMul x_v x_r y_v3 y_v1' y_v1 =
    wRegWrite1 (λv11. Inst (Arith (IMul v11 y_v1 y_v1' y_v3))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_IMul (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v1' : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v11 => Inst (Arith (IMul v11 y_v1 y_v1' y_v3))) x_r x_v

/- HOL4: ∀x_v x_r y_v1' y_v1.
    wRegWrite1_lam_Inst_Arith_Div x_v x_r y_v1' y_v1 = wRegWrite1 (λv10. Inst (Arith (Div v10 y_v1 y_v1'))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_Div (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1' : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v10 => Inst (Arith (asm.Div v10 y_v1 y_v1'))) x_r x_v

/- HOL4: ∀x_v x_r y_v1'' y_v1' y_v0.
    wRegWrite1_lam_Inst_Arith_Bino x_v x_r y_v1'' y_v1' y_v0 =
    wRegWrite1 (λv12. Inst (Arith (Binop y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_Bino (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v1'' : Nat) (y_v1' : Nat) (y_v0 : binop) : stackLang.prog :=
  wRegWrite1 (fun v12 => Inst (Arith (Binop y_v0 v12 y_v1' (Reg y_v1'')))) x_r x_v

/- HOL4: ∀x_v x_r y_v0' y_v1' y_v0.
    wRegWrite1_lam_Inst_Arith_Bino_2 x_v x_r y_v0' y_v1' y_v0 =
    wRegWrite1 (λv9. Inst (Arith (Binop y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_Bino_2 (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v0' : Int) (y_v1' : Nat) (y_v0 : binop) : stackLang.prog :=
  wRegWrite1 (fun v9 => Inst (Arith (Binop y_v0 v9 y_v1' (Imm y_v0')))) x_r x_v

/- HOL4: ∀x_v x_r y_v3 y_v1' y_v1.
    wRegWrite1_lam_Inst_Arith_AddO x_v x_r y_v3 y_v1' y_v1 =
    wRegWrite1 (λv11. Inst (Arith (AddOverflow v11 y_v1 y_v1' y_v3))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_AddO (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v1' : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v11 => Inst (Arith (AddOverflow v11 y_v1 y_v1' y_v3))) x_r x_v

/- HOL4: ∀x_v x_r y_v3 y_v1' y_v1.
    wRegWrite1_lam_Inst_Arith_AddC x_v x_r y_v3 y_v1' y_v1 =
    wRegWrite1 (λv11. Inst (Arith (AddCarry v11 y_v1 y_v1' y_v3))) x_r x_v -/
def wRegWrite1_lam_Inst_Arith_AddC (x_v : Nat × Nat × Nat) (x_r : Nat) (y_v3 : Nat) (y_v1' : Nat) (y_v1 : Nat) : stackLang.prog :=
  wRegWrite1 (fun v11 => Inst (Arith (AddCarry v11 y_v1 y_v1' y_v3))) x_r x_v

/- HOL4: ∀cv_c.
    cv_wordLang_cutsets_max cv_c =
    cv_max (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_fst cv_c))))
      (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_snd cv_c)))) -/
def cv_wordLang_cutsets_max (cv_c : cv) : cv :=
  cv_max (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_fst cv_c))))
    (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_snd cv_c))))

/- HOL4: (∀cv_v.
     cv_wordLang_max_var_exp cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_max (cv_wordLang_max_var_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_wordLang_max_var_exp (cv_snd (cv_snd (cv_snd cv_v)))))
             (cv_backend_cv_max_var_exp_list (cv_snd (cv_snd cv_v)))) (cv_wordLang_max_var_exp (cv_snd cv_v)))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv_snd cv_v))
          (cv$Num 0))) ∧
  ∀cv_v.
    cv_backend_cv_max_var_exp_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_max (cv_wordLang_max_var_exp (cv_fst cv_v)) (cv_backend_cv_max_var_exp_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_wordLang_max_var_exp (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_max (cv_wordLang_max_var_exp (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_wordLang_max_var_exp (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv_backend_cv_max_var_exp_list (cv_snd (cv_snd cv_v))))
      (cv_wordLang_max_var_exp (cv_snd cv_v)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv_snd cv_v))
      (cv.Num 0))
def cv_backend_cv_max_var_exp_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_max (cv_wordLang_max_var_exp (cv_fst cv_v)) (cv_backend_cv_max_var_exp_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_bits cv_v.
    cv_wordLang_max_var_inst cv_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_eq cv_bits (cv$Num 64)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_if (cv_eq cv_bits (cv$Num 64)) (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Num 0))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                     (cv$Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                     (cv$Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv_max
                           (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv_misc_max3 (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))) (cv$Num 0)))))
            (cv_fst (cv_snd cv_v)))) (cv$Num 0) -/
def cv_wordLang_max_var_inst (cv_bits : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) (cv.Num 0)
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_eq cv_bits (cv.Num 64)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_if (cv_eq cv_bits (cv.Num 64)) (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv.Num 0))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
              (cv.Num 0))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))
              (cv.Num 0))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (cv_max
                  (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_max (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv_misc_max3 (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv_max (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (cv_fst (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_bits.
    cv_wordLang_max_var cv_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv_rich_list_MAX_LIST
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                     (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_wordLang_max_var_exp (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_rich_list_MAX_LIST
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv$Pair
                                    (cv_wordLang_cutsets_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                    (cv$Num 0))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v)) (cv_max (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                     (cv_rich_list_MAX_LIST
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv$Pair
                                          (cv_wordLang_cutsets_max
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0)))))))))
                  (cv_fst (cv_snd cv_v))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv_rich_list_MAX_LIST (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv_snd cv_v))
                  (cv_rich_list_MAX_LIST
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv_max (cv_fst (cv_snd cv_v)) (cv_wordLang_cutsets_max (cv_snd (cv_snd cv_v))))
                     (cv_misc_max3 (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_fst (cv_snd cv_v)))))
                        (cv_wordLang_max_var cv_bits (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (let
                     cv0 =
                       cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                         (cv_fst (cv_snd (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_max (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv$Num 0))
                   in
                     cv_misc_max3 cv0 (cv_wordLang_max_var cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                       (cv_wordLang_max_var cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_max (cv_wordLang_max_var cv_bits (cv_fst (cv_snd cv_v)))
                        (cv_wordLang_max_var cv_bits (cv_snd (cv_snd cv_v))))
                     (let
                        cv0 = cv_rich_list_MAX_LIST (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                   (let
                                      cv1 =
                                        cv_max cv0
                                          (cv_wordLang_cutsets_max (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                                      cv2 =
                                        cv_misc_max3 (cv_rich_list_MAX_LIST (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))))
                                          cv1
                                          (cv_wordLang_max_var cv_bits
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    in
                                      cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                              (cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                 cv2
                                                 (cv_wordLang_max_var cv_bits
                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                              (cv$Num 0)) (cv$Num 0)) cv2) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv0))
                  (cv_wordLang_max_var cv_bits (cv_snd cv_v))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv_max (cv_snd (cv_snd cv_v)) (cv_wordLang_max_var_exp (cv_fst (cv_snd cv_v))))
                     (cv_wordLang_max_var_exp (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv_max (cv_fst (cv_snd cv_v)) (cv_wordLang_max_var_exp (cv_snd (cv_snd cv_v))))
                     (cv_wordLang_max_var_inst cv_bits (cv_snd cv_v)))
                  (cv_rich_list_MAX_LIST
                     (cv_APPEND (cv_map_fst (cv_snd (cv_snd cv_v))) (cv_map_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0) -/
def cv_wordLang_max_var : cv → cv → cv
  | cv_bits, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv_rich_list_MAX_LIST
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
                (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_wordLang_max_var_exp (cv_snd (cv_snd (cv_snd cv_v))))))
              (cv_rich_list_MAX_LIST
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Pair (cv_wordLang_cutsets_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (cv.Num 0))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v)) (cv_max (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                (cv_rich_list_MAX_LIST
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv.Pair (cv_wordLang_cutsets_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv.Num 0)))))))))
              (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv_max (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
              (cv.Num 0))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv_rich_list_MAX_LIST (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) (cv_snd cv_v))
              (cv_rich_list_MAX_LIST
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv_max (cv_fst (cv_snd cv_v)) (cv_wordLang_cutsets_max (cv_snd (cv_snd cv_v)))
              else
                cv_misc_max3 (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_fst (cv_snd cv_v)))))
                  (cv_wordLang_max_var cv_bits (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_rich_list_MAX_LIST (cv_map_fst (cv_toAList (cv_snd (cv_snd (cv_snd cv_v))))))
            else
              let cv0 :=
                cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_max (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Num 0));
              cv_misc_max3 cv0 (cv_wordLang_max_var cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_wordLang_max_var cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv_max (cv_wordLang_max_var cv_bits (cv_fst (cv_snd cv_v)))
                  (cv_wordLang_max_var cv_bits (cv_snd (cv_snd cv_v)))
              else
                let cv0 := cv_rich_list_MAX_LIST (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        let cv1 := cv_max cv0 (cv_wordLang_cutsets_max (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))));
                        let cv2 :=
                          cv_misc_max3 (cv_rich_list_MAX_LIST (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))) cv1
                            (cv_wordLang_max_var cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))));
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                              cv_misc_max3 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv2
                                (cv_wordLang_max_var cv_bits
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                            else cv.Num 0
                          else cv.Num 0
                        else cv2
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else cv0
            else cv_wordLang_max_var cv_bits (cv_snd cv_v)
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv_max (cv_snd (cv_snd cv_v)) (cv_wordLang_max_var_exp (cv_fst (cv_snd cv_v))))
                (cv_wordLang_max_var_exp (cv_snd (cv_snd cv_v))))
              (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv_max (cv_fst (cv_snd cv_v)) (cv_wordLang_max_var_exp (cv_snd (cv_snd cv_v))))
                (cv_wordLang_max_var_inst cv_bits (cv_snd cv_v)))
              (cv_rich_list_MAX_LIST (cv_APPEND (cv_map_fst (cv_snd (cv_snd cv_v))) (cv_map_snd (cv_snd (cv_snd cv_v))))))
    else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_x cv_v.
    cv_word_to_stack_wStackStore cv_v cv_x =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv_word_to_stack_wStackStore (cv_snd cv_v) cv_x)
               (cv$Pair (cv$Num 25) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))))) (cv$Num 0)) cv_x -/
def cv_word_to_stack_wStackStore (cv_v : cv) (cv_x : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv_word_to_stack_wStackStore (cv_snd cv_v) cv_x)
          (cv.Pair (cv.Num 25) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))))
      (cv.Num 0))
    cv_x

/- HOL4: ∀cv_x cv_v.
    cv_word_to_stack_wStackLoad cv_v cv_x =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
               (cv_word_to_stack_wStackLoad (cv_snd cv_v) cv_x))) (cv$Num 0)) cv_x -/
def cv_word_to_stack_wStackLoad (cv_v : cv) (cv_x : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))))
          (cv_word_to_stack_wStackLoad (cv_snd cv_v) cv_x)))
      (cv.Num 0))
    cv_x

/- HOL4: ∀cv_v.
    cv_word_to_stack_bits_to_word cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_fst cv_v) (cv_add (cv_mul (cv$Num 2) (cv_word_to_stack_bits_to_word (cv_snd cv_v))) (cv$Num 1))
         (cv_mul (cv$Num 2) (cv_word_to_stack_bits_to_word (cv_snd cv_v)))) (cv$Num 0) -/
def cv_word_to_stack_bits_to_word (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_fst cv_v) (cv_add (cv_mul (cv.Num 2) (cv_word_to_stack_bits_to_word (cv_snd cv_v))) (cv.Num 1))
      (cv_mul (cv.Num 2) (cv_word_to_stack_bits_to_word (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_xs cv_d.
    cv_word_to_stack_word_list cv_xs cv_d =
    cv_if (cv_if (cv_sub (cv$Num 1) (cv_lt cv_d (cv_LENGTH cv_xs))) (cv$Num 1) (cv_eq cv_d (cv$Num 0)))
      (cv$Pair (cv_word_to_stack_bits_to_word cv_xs) (cv$Num 0))
      (cv$Pair (cv_word_to_stack_bits_to_word (cv_APPEND (cv_TAKE cv_d cv_xs) (cv$Pair (cv$Num 1) (cv$Num 0))))
         (cv_word_to_stack_word_list (cv_DROP cv_d cv_xs) cv_d)) -/
def cv_word_to_stack_word_list : cv → cv → cv
  | cv_xs, cv_d =>
    if h : c2b (cv_if (cv_sub (cv.Num 1) (cv_lt cv_d (cv_LENGTH cv_xs))) (cv.Num 1) (cv_eq cv_d (cv.Num 0))) then
      cv.Pair (cv_word_to_stack_bits_to_word cv_xs) (cv.Num 0)
    else
      cv.Pair (cv_word_to_stack_bits_to_word (cv_APPEND (cv_TAKE cv_d cv_xs) (cv.Pair (cv.Num 1) (cv.Num 0))))
        (cv_word_to_stack_word_list (cv_DROP cv_d cv_xs) cv_d)
  termination_by xs _ => c2n (cv_LENGTH xs)
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_live cv_k cv_f.
    cv_word_to_stack_write_bitmap cv_bits cv_live cv_k cv_f =
    (let
       cv0 = cv_MAP_lam_pair_CASE_lam_lam_____' (cv_toAList cv_live) cv_k cv_f
     in
       cv_word_to_stack_word_list
         (cv_APPEND (cv_genlist_0_lam_IN_LIST_TO_SET cv_f cv0 (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 0)))
         (cv_sub cv_bits (cv$Num 1))) -/
def cv_word_to_stack_write_bitmap (cv_bits : cv) (cv_live : cv) (cv_k : cv) (cv_f : cv) : cv :=
  let cv0 := cv_MAP_lam_pair_CASE_lam_lam_____' (cv_toAList cv_live) cv_k cv_f;
  cv_word_to_stack_word_list
    (cv_APPEND (cv_genlist_0_lam_IN_LIST_TO_SET cv_f cv0 (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0)))
    (cv_sub cv_bits (cv.Num 1))

/- HOL4: ∀cv_r cv_v.
    cv_word_to_stack_wReg2 cv_r cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_div cv_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_v)) (cv$Pair (cv$Num 0) cv0)
              (cv$Pair
                 (cv$Pair
                    (cv$Pair (cv_add (cv_fst cv_v) (cv$Num 1))
                       (cv_sub (cv_sub (cv_fst (cv_snd cv_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_v)))) (cv$Num 0))
                 (cv_add (cv_fst cv_v) (cv$Num 1)))) (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_wReg2 (cv_r : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 := cv_div cv_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_v)) (cv.Pair (cv.Num 0) cv0)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv_add (cv_fst cv_v) (cv.Num 1))
              (cv_sub (cv_sub (cv_fst (cv_snd cv_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_v))))
            (cv.Num 0))
          (cv_add (cv_fst cv_v) (cv.Num 1))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_r cv_v.
    cv_word_to_stack_wReg1 cv_r cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_div cv_r (cv$Num 2)
          in
            cv_if (cv_lt cv0 (cv_fst cv_v)) (cv$Pair (cv$Num 0) cv0)
              (cv$Pair
                 (cv$Pair
                    (cv$Pair (cv_fst cv_v)
                       (cv_sub (cv_sub (cv_fst (cv_snd cv_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_v)))) (cv$Num 0))
                 (cv_fst cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_wReg1 (cv_r : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 := cv_div cv_r (cv.Num 2);
      cv_if (cv_lt cv0 (cv_fst cv_v)) (cv.Pair (cv.Num 0) cv0)
        (cv.Pair
          (cv.Pair
            (cv.Pair (cv_fst cv_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_v)) (cv.Num 1)) (cv_sub cv0 (cv_fst cv_v))))
            (cv.Num 0))
          (cv_fst cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_word_to_stack_wMoveSingle cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                  (let
                     cv1 = cv$Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_fst cv0))
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv1)))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv1)))
                             (cv$Pair (cv$Num 6)
                                (cv$Pair
                                   (cv$Pair (cv$Num 27)
                                      (cv$Pair (cv_fst (cv_snd cv0))
                                         (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))
                                            (cv_sub (cv_snd (cv_snd cv1)) (cv_fst (cv_snd cv0))))))
                                   (cv$Pair (cv$Num 25)
                                      (cv$Pair (cv_fst (cv_snd cv0))
                                         (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))
                                            (cv_sub (cv_snd (cv_fst cv1)) (cv_fst (cv_snd cv0))))))))
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv$Pair (cv$Num 25)
                                   (cv$Pair (cv_snd (cv_snd cv1))
                                      (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))
                                         (cv_sub (cv_snd (cv_fst cv1)) (cv_fst (cv_snd cv0)))))) (cv$Num 0)))
                          (cv_if (cv_ispair (cv_fst cv1))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv1)))
                                (cv$Pair (cv$Num 27)
                                   (cv$Pair (cv_snd (cv_fst cv1))
                                      (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 1))
                                         (cv_sub (cv_snd (cv_snd cv1)) (cv_fst (cv_snd cv0))))))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv_snd (cv_fst cv1))
                                                  (cv$Pair (cv_snd (cv_snd cv1))
                                                     (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv1))))))))) (cv$Num 0)))
                             (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_to_stack_wMoveSingle (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
          (let cv1 := cv.Pair (cv_fst (cv_fst cv0)) (cv_snd (cv_fst cv0));
          cv_if (cv_ispair cv1)
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv1)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv1)))
                (cv.Pair (cv.Num 6)
                  (cv.Pair
                    (cv.Pair (cv.Num 27)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1))
                          (cv_sub (cv_snd (cv_snd cv1)) (cv_fst (cv_snd cv0))))))
                    (cv.Pair (cv.Num 25)
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1))
                          (cv_sub (cv_snd (cv_fst cv1)) (cv_fst (cv_snd cv0))))))))
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv.Pair (cv.Num 25)
                    (cv.Pair (cv_snd (cv_snd cv1))
                      (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1))
                        (cv_sub (cv_snd (cv_fst cv1)) (cv_fst (cv_snd cv0))))))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_fst cv1))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv1)))
                  (cv.Pair (cv.Num 27)
                    (cv.Pair (cv_snd (cv_fst cv1))
                      (cv_sub (cv_sub (cv_fst (cv_snd (cv_snd cv0))) (cv.Num 1))
                        (cv_sub (cv_snd (cv_snd cv1)) (cv_fst (cv_snd cv0))))))
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_snd (cv_fst cv1))
                              (cv.Pair (cv_snd (cv_snd cv1)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv1)))))))))
                    (cv.Num 0)))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_kf.
    cv_word_to_stack_wMoveAux cv_v cv_kf =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv_word_to_stack_wMoveSingle (cv_fst cv_v) cv_kf)
               (cv_word_to_stack_wMoveAux (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_kf)))
         (cv_word_to_stack_wMoveSingle (cv_fst cv_v) cv_kf)) (cv$Num 0) -/
def cv_word_to_stack_wMoveAux (cv_v : cv) (cv_kf : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv_word_to_stack_wMoveSingle (cv_fst cv_v) cv_kf)
          (cv_word_to_stack_wMoveAux (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_kf)))
      (cv_word_to_stack_wMoveSingle (cv_fst cv_v) cv_kf))
    (cv.Num 0)

/- HOL4: ∀cv_xs cv_v.
    cv_word_to_stack_wMove cv_xs cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_word_to_stack_wMoveAux
            (cv_map_pair_format_var_format_var (cv_parmove_parmove (cv_map_pair_DIV2_DIV2 cv_xs)) (cv_fst cv_v))
            (cv$Pair (cv_fst cv_v) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_wMove (cv_xs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_word_to_stack_wMoveAux
        (cv_map_pair_format_var_format_var (cv_parmove_parmove (cv_map_pair_DIV2_DIV2 cv_xs)) (cv_fst cv_v))
        (cv.Pair (cv_fst cv_v) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_live cv_bitmaps cv_v.
    cv_word_to_stack_wLive cv_bits cv_live cv_bitmaps cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_sub (cv_fst (cv_snd cv_v)) (cv$Num 0))
            (let
               cv0 =
                 cv_word_to_stack_insert_bitmap
                   (cv_word_to_stack_write_bitmap cv_bits (cv_snd cv_live) (cv_fst cv_v) (cv_snd (cv_snd cv_v)))
                   cv_bitmaps
             in
               cv_if (cv_ispair cv0)
                 (cv$Pair
                    (cv$Pair (cv$Num 6)
                       (cv$Pair
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_v) (cv_add (cv_snd cv0) (cv$Num 1)))))
                          (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_v) (cv$Num 0))))) (cv_fst cv0)) (cv$Num 0))
            (cv$Pair (cv$Num 0) cv_bitmaps)) (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_wLive (cv_bits : cv) (cv_live : cv) (cv_bitmaps : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_sub (cv_fst (cv_snd cv_v)) (cv.Num 0))
        (let cv0 :=
          cv_word_to_stack_insert_bitmap
            (cv_word_to_stack_write_bitmap cv_bits (cv_snd cv_live) (cv_fst cv_v) (cv_snd (cv_snd cv_v))) cv_bitmaps;
        cv_if (cv_ispair cv0)
          (cv.Pair
            (cv.Pair (cv.Num 6)
              (cv.Pair
                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_v) (cv_add (cv_snd cv0) (cv.Num 1)))))
                (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 0)))))
            (cv_fst cv0))
          (cv.Num 0))
        (cv.Pair (cv.Num 0) cv_bitmaps))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_aw cv_v cv_kf.
    cv_word_to_stack_wInst cv_aw cv_v cv_kf =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 15)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 14)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (let
                                cv1 =
                                  cv_if (cv_eq cv_aw (cv$Num 1)) (cv$Pair (cv$Num 0) (cv$Num 0))
                                    (cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf)
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair (cv$Num 4)
                                           (cv$Pair (cv$Num 13)
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                 (cv$Pair (cv_snd cv0) (cv_snd cv1))))))) (cv$Num 0)) (cv$Num 0))
                        (cv_if (cv_eq cv_aw (cv$Num 1))
                           (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                           (cv_wRegWrite2_lam_wRegWrite1_lam_ cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                              (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 11)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 10)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 9)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 7)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 6)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 5)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv_wRegWrite1_lam_Inst_FP_FPEqual cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv_wRegWrite1_lam_Inst_FP_FPLessE cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv_wRegWrite1_lam_Inst_FP_FPLess cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (let
                                cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair (cv$Num 3)
                                           (cv$Pair (cv$Num 7)
                                              (cv$Pair (cv_snd cv1)
                                                 (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (let
                                cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair (cv$Num 3)
                                           (cv$Pair (cv$Num 5)
                                              (cv$Pair (cv_snd cv1)
                                                 (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (let
                                cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair (cv$Num 3)
                                           (cv$Pair (cv$Num 4)
                                              (cv$Pair (cv_snd cv1)
                                                 (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                  (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv_wRegWrite1_lam_Inst_Mem_Load32 cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv_wRegWrite1_lam_Inst_Mem_Load8_ cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv_wRegWrite1_lam_Inst_Mem_Load_A cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv0))))))))
                             (cv$Num 0))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (let
                                cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                              in
                                cv_if (cv_ispair cv1)
                                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                     (cv_wRegWrite1_lam_Inst_Arith_IMul cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                                  (cv$Num 0)) (cv$Num 0)))
                     (let
                        cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                           in
                             cv_if (cv_ispair cv1)
                               (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                  (cv_wRegWrite1_lam_Inst_Arith_SubO cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                               (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (let
                        cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                           in
                             cv_if (cv_ispair cv1)
                               (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                  (cv_wRegWrite1_lam_Inst_Arith_AddO cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                               (cv$Num 0)) (cv$Num 0))
                     (let
                        cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                           in
                             cv_if (cv_ispair cv1)
                               (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                  (cv_wRegWrite1_lam_Inst_Arith_AddC cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                               (cv$Num 0)) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv_snd cv0)))))))))
                             (cv$Num 0))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 2))))))))
                     (let
                        cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                           in
                             cv_if (cv_ispair cv1)
                               (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                  (cv_wRegWrite1_lam_Inst_Arith_Div cv_kf (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv1)
                                     (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (let
                           cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                         in
                           cv_if (cv_ispair cv0)
                             (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                (cv_wRegWrite1_lam_Inst_Arith_Shif_2 cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0)
                                   (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (let
                              cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                            in
                              cv_if (cv_ispair cv0)
                                (let
                                   cv1 =
                                     cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       cv_kf
                                 in
                                   cv_if (cv_ispair cv1)
                                     (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                        (cv_wRegWrite1_lam_Inst_Arith_Shif cv_kf
                                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1) (cv_snd cv0)
                                           (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                           (let
                              cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                            in
                              cv_if (cv_ispair cv0)
                                (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                   (cv_wRegWrite1_lam_Inst_Arith_Bino_2 cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0)
                                      (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (let
                                 cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                               in
                                 cv_if (cv_ispair cv0)
                                   (let
                                      cv1 =
                                        cv_word_to_stack_wReg2
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf
                                    in
                                      cv_if (cv_ispair cv1)
                                        (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                           (cv_wRegWrite1_lam_Inst_Arith_Bino cv_kf
                                              (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1) (cv_snd cv0)
                                              (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
                        (cv$Num 0)))))
            (cv_wRegWrite1_lam_Inst_Const cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
      (cv$Pair (cv$Num 1) (cv$Num 0)) -/
def cv_word_to_stack_wInst (cv_aw : cv) (cv_v : cv) (cv_kf : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (let cv1 :=
                    cv_if (cv_eq cv_aw (cv.Num 1)) (cv.Pair (cv.Num 0) (cv.Num 0))
                      (cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf);
                  cv_if (cv_ispair cv1)
                    (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 13)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_snd cv0) (cv_snd cv1)))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv_if (cv_eq cv_aw (cv.Num 1))
                  (cv_wRegWrite1_lam_Inst_FP_FPMovTo_2 cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                  (cv_wRegWrite2_lam_wRegWrite1_lam_ cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                    (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 9)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 8)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_wRegWrite1_lam_Inst_FP_FPEqual cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv_wRegWrite1_lam_Inst_FP_FPLessE cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_wRegWrite1_lam_Inst_FP_FPLess cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf;
                  cv_if (cv_ispair cv1)
                    (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv_snd cv1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf;
                  cv_if (cv_ispair cv1)
                    (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_snd cv1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf;
                  cv_if (cv_ispair cv1)
                    (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_snd cv1) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv_wRegWrite1_lam_Inst_Mem_Load32 cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv_wRegWrite1_lam_Inst_Mem_Load8_ cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv_wRegWrite1_lam_Inst_Mem_Load_A cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 9)
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv0))))))))
                  (cv.Num 0))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv0)
                  (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                  cv_if (cv_ispair cv1)
                    (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                      (cv_wRegWrite1_lam_Inst_Arith_IMul cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                    (cv.Num 0))
                  (cv.Num 0)))
              (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
              cv_if (cv_ispair cv0)
                (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                cv_if (cv_ispair cv1)
                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                    (cv_wRegWrite1_lam_Inst_Arith_SubO cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
              cv_if (cv_ispair cv0)
                (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                cv_if (cv_ispair cv1)
                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                    (cv_wRegWrite1_lam_Inst_Arith_AddO cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))
              (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
              cv_if (cv_ispair cv0)
                (let cv1 := cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                cv_if (cv_ispair cv1)
                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                    (cv_wRegWrite1_lam_Inst_Arith_AddC cv_kf (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv_snd cv0)))))))))
                  (cv.Num 0))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 2))))))))
              (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
              cv_if (cv_ispair cv0)
                (let cv1 := cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf;
                cv_if (cv_ispair cv1)
                  (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                    (cv_wRegWrite1_lam_Inst_Arith_Div cv_kf (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv1) (cv_snd cv0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                cv_if (cv_ispair cv0)
                  (cv_word_to_stack_wStackLoad (cv_fst cv0)
                    (cv_wRegWrite1_lam_Inst_Arith_Shif_2 cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0)
                      (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv.Num 0))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                  cv_if (cv_ispair cv0)
                    (let cv1 := cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf;
                    cv_if (cv_ispair cv1)
                      (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                        (cv_wRegWrite1_lam_Inst_Arith_Shif cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1)
                          (cv_snd cv0) (cv_fst (cv_snd (cv_snd cv_v)))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv_if (cv_ispair (cv_snd cv_v))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                  cv_if (cv_ispair cv0)
                    (cv_word_to_stack_wStackLoad (cv_fst cv0)
                      (cv_wRegWrite1_lam_Inst_Arith_Bino_2 cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv0)
                        (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv.Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (let cv0 := cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf;
                    cv_if (cv_ispair cv0)
                      (let cv1 :=
                        cv_word_to_stack_wReg2 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf;
                      cv_if (cv_ispair cv1)
                        (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                          (cv_wRegWrite1_lam_Inst_Arith_Bino cv_kf (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1)
                            (cv_snd cv0) (cv_fst (cv_snd (cv_snd cv_v)))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0)))))
        (cv_wRegWrite1_lam_Inst_Const cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    (cv.Pair (cv.Num 1) (cv.Num 0))

/- HOL4: ∀cv_k.
    cv_word_to_stack_store_consts_stub cv_k =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv$Pair (cv$Num 11) (cv$Pair cv_k (cv$Pair (cv_add cv_k (cv$Num 1)) (cv$Num 0))))
         (cv$Pair (cv$Num 13) (cv$Num 0))) -/
def cv_word_to_stack_store_consts_stub (cv_k : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair (cv.Pair (cv.Num 11) (cv.Pair cv_k (cv.Pair (cv_add cv_k (cv.Num 1)) (cv.Num 0))))
      (cv.Pair (cv.Num 13) (cv.Num 0)))

/- HOL4: ∀cv_v cv_start cv_p cv_offset cv_i.
    cv_word_to_stack_stack_move cv_v cv_start cv_offset cv_i cv_p =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (let
         cv0 = cv_sub cv_v (cv$Num 1)
       in
         cv$Pair (cv$Num 6)
           (cv$Pair (cv_word_to_stack_stack_move cv0 (cv_add cv_start (cv$Num 1)) cv_offset cv_i cv_p)
              (cv$Pair (cv$Num 6)
                 (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_i (cv_add cv_start cv_offset)))
                    (cv$Pair (cv$Num 25) (cv$Pair cv_i cv_start)))))) cv_p -/
def cv_word_to_stack_stack_move (cv_v : cv) (cv_start : cv) (cv_offset : cv) (cv_i : cv) (cv_p : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (let cv0 := cv_sub cv_v (cv.Num 1);
    cv.Pair (cv.Num 6)
      (cv.Pair (cv_word_to_stack_stack_move cv0 (cv_add cv_start (cv.Num 1)) cv_offset cv_i cv_p)
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_i (cv_add cv_start cv_offset)))
            (cv.Pair (cv.Num 25) (cv.Pair cv_i cv_start))))))
    cv_p

/- HOL4: ∀cv_dest cv_arg_count cv_v.
    cv_word_to_stack_StackArgs cv_dest cv_arg_count cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_word_to_stack_stack_arg_count cv_dest cv_arg_count (cv_fst cv_v)
          in
            cv_word_to_stack_stack_move cv0 (cv$Num 0) (cv_fst (cv_snd cv_v)) (cv_fst cv_v) (cv$Pair (cv$Num 23) cv0))
         (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_StackArgs (cv_dest : cv) (cv_arg_count : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 := cv_word_to_stack_stack_arg_count cv_dest cv_arg_count (cv_fst cv_v);
      cv_word_to_stack_stack_move cv0 (cv.Num 0) (cv_fst (cv_snd cv_v)) (cv_fst cv_v) (cv.Pair (cv.Num 23) cv0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_perf cv_dest cv_arg_count cv_v.
    cv_word_to_stack_StackHandlerArgs cv_perf cv_dest cv_arg_count cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_word_to_stack_StackArgs cv_dest cv_arg_count
            (cv$Pair (cv_fst cv_v)
               (cv$Pair (cv_add (cv_fst (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf))
                  (cv_add (cv_snd (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf))))) (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_StackHandlerArgs (cv_perf : cv) (cv_dest : cv) (cv_arg_count : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_word_to_stack_StackArgs cv_dest cv_arg_count
        (cv.Pair (cv_fst cv_v)
          (cv.Pair (cv_add (cv_fst (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf))
            (cv_add (cv_snd (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_dest cv_arg_count cv_v.
    cv_word_to_stack_stack_free cv_dest cv_arg_count cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_sub (cv_fst (cv_snd cv_v)) (cv_word_to_stack_stack_arg_count cv_dest cv_arg_count (cv_fst cv_v)))
         (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_stack_free (cv_dest : cv) (cv_arg_count : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_sub (cv_fst (cv_snd cv_v)) (cv_word_to_stack_stack_arg_count cv_dest cv_arg_count (cv_fst cv_v))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_n cv_p.
    cv_word_to_stack_SeqStackFree cv_n cv_p =
    cv_if (cv_lt (cv$Num 0) cv_n) (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 24) cv_n) cv_p)) cv_p -/
def cv_word_to_stack_SeqStackFree (cv_n : cv) (cv_p : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n) (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 24) cv_n) cv_p)) cv_p

/- HOL4: ∀cv_perf cv_k.
    cv_word_to_stack_raise_stub cv_perf cv_k =
    cv$Pair (cv$Num 6)
      (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair cv_k (cv$Num 11)))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 30) cv_k)
               (cv$Pair (cv$Num 6)
                  (cv$Pair
                     (cv_if cv_perf
                        (cv_stackLang_list_Seq
                           (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_k (cv$Num 3)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 3)
                                             (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0))
                                                (cv$Pair cv_k (cv$Pair (cv$Num 0) cv_k)))))))
                                 (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_k (cv$Num 4)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv_word_to_stack_perf_rbp (cv$Num 0))
                                                      (cv$Pair cv_k (cv$Pair (cv$Num 0) cv_k))))))) (cv$Num 0))))))
                        (cv$Num 0))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_k (cv$Num 2)))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 11) cv_k))
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_k (cv$Num 1)))
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Pair (cv$Num 24) (cv_word_to_stack_handler_slots cv_perf))
                                             (cv$Pair (cv$Num 12) cv_k)))))))))))))) -/
def cv_word_to_stack_raise_stub (cv_perf : cv) (cv_k : cv) : cv :=
  cv.Pair (cv.Num 6)
    (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair cv_k (cv.Num 11)))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 30) cv_k)
          (cv.Pair (cv.Num 6)
            (cv.Pair
              (cv_if cv_perf
                (cv_stackLang_list_Seq
                  (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_k (cv.Num 3)))
                    (cv.Pair
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Num 2)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 3)
                              (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0))
                                (cv.Pair cv_k (cv.Pair (cv.Num 0) cv_k)))))))
                      (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_k (cv.Num 4)))
                        (cv.Pair
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 0)
                                (cv.Pair (cv.Num 3)
                                  (cv.Pair (cv_word_to_stack_perf_rbp (cv.Num 0))
                                    (cv.Pair cv_k (cv.Pair (cv.Num 0) cv_k)))))))
                          (cv.Num 0))))))
                (cv.Num 0))
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_k (cv.Num 2)))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 11) cv_k))
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_k (cv.Num 1)))
                          (cv.Pair (cv.Num 6)
                            (cv.Pair (cv.Pair (cv.Num 24) (cv_word_to_stack_handler_slots cv_perf))
                              (cv.Pair (cv.Num 12) cv_k))))))))))))))

/- HOL4: ∀cv_perf cv_l1 cv_l2 cv_v.
    cv_word_to_stack_PushHandler cv_perf cv_l1 cv_l2 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 23) (cv_word_to_stack_handler_slots cv_perf))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_v) (cv$Num 1))))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_v) (cv$Num 0)))
                           (cv$Pair (cv$Num 6)
                              (cv$Pair (cv$Pair (cv$Num 18) (cv$Pair (cv_fst cv_v) (cv$Pair cv_l1 cv_l2)))
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_v) (cv$Num 1)))
                                       (cv$Pair (cv$Num 6)
                                          (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv_v) (cv$Num 11)))
                                             (cv$Pair (cv$Num 6)
                                                (cv$Pair (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_v) (cv$Num 2)))
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair
                                                         (cv_if cv_perf
                                                            (cv_stackLang_list_Seq
                                                               (cv$Pair
                                                                  (cv$Pair (cv$Num 1)
                                                                     (cv$Pair (cv$Num 2)
                                                                        (cv$Pair (cv$Num 0)
                                                                           (cv$Pair (cv$Num 3)
                                                                              (cv$Pair (cv_fst cv_v)
                                                                                 (cv$Pair
                                                                                    (cv_word_to_stack_perf_rsp
                                                                                       (cv$Num 0))
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_word_to_stack_perf_rsp
                                                                                          (cv$Num 0)))))))))
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 25)
                                                                        (cv$Pair (cv_fst cv_v) (cv$Num 3)))
                                                                     (cv$Pair
                                                                        (cv$Pair (cv$Num 1)
                                                                           (cv$Pair (cv$Num 2)
                                                                              (cv$Pair (cv$Num 0)
                                                                                 (cv$Pair (cv$Num 3)
                                                                                    (cv$Pair (cv_fst cv_v)
                                                                                       (cv$Pair
                                                                                          (cv_word_to_stack_perf_rbp
                                                                                             (cv$Num 0))
                                                                                          (cv$Pair (cv$Num 0)
                                                                                             (cv_word_to_stack_perf_rbp
                                                                                                (cv$Num 0)))))))))
                                                                        (cv$Pair
                                                                           (cv$Pair (cv$Num 25)
                                                                              (cv$Pair (cv_fst cv_v) (cv$Num 4)))
                                                                           (cv$Num 0)))))) (cv$Num 0))
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv$Pair (cv$Num 29) (cv_fst cv_v))
                                                               (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 11) (cv_fst cv_v)))))))))))))))))))))
         (cv$Num 0)) (cv$Num 0) -/
def cv_word_to_stack_PushHandler (cv_perf : cv) (cv_l1 : cv) (cv_l2 : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 23) (cv_word_to_stack_handler_slots cv_perf))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_v) (cv.Num 1))))
              (cv.Pair (cv.Num 6)
                (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 0)))
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv.Pair (cv.Num 18) (cv.Pair (cv_fst cv_v) (cv.Pair cv_l1 cv_l2)))
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 1)))
                          (cv.Pair (cv.Num 6)
                            (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_v) (cv.Num 11)))
                              (cv.Pair (cv.Num 6)
                                (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 2)))
                                  (cv.Pair (cv.Num 6)
                                    (cv.Pair
                                      (cv_if cv_perf
                                        (cv_stackLang_list_Seq
                                          (cv.Pair
                                            (cv.Pair (cv.Num 1)
                                              (cv.Pair (cv.Num 2)
                                                (cv.Pair (cv.Num 0)
                                                  (cv.Pair (cv.Num 3)
                                                    (cv.Pair (cv_fst cv_v)
                                                      (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0))
                                                        (cv.Pair (cv.Num 0)
                                                          (cv_word_to_stack_perf_rsp (cv.Num 0)))))))))
                                            (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 3)))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 1)
                                                  (cv.Pair (cv.Num 2)
                                                    (cv.Pair (cv.Num 0)
                                                      (cv.Pair (cv.Num 3)
                                                        (cv.Pair (cv_fst cv_v)
                                                          (cv.Pair (cv_word_to_stack_perf_rbp (cv.Num 0))
                                                            (cv.Pair (cv.Num 0)
                                                              (cv_word_to_stack_perf_rbp (cv.Num 0)))))))))
                                                (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair (cv_fst cv_v) (cv.Num 4)))
                                                  (cv.Num 0))))))
                                        (cv.Num 0))
                                      (cv.Pair (cv.Num 6)
                                        (cv.Pair (cv.Pair (cv.Num 29) (cv_fst cv_v))
                                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 11) (cv_fst cv_v)))))))))))))))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_perf cv_v cv_prog.
    cv_word_to_stack_PopHandler cv_perf cv_v cv_prog =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv$Pair (cv$Num 6)
            (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair (cv_fst cv_v) (cv$Num 2)))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 11) (cv_fst cv_v)))
                     (cv$Pair (cv$Num 6)
                        (cv$Pair (cv$Pair (cv$Num 24) (cv_word_to_stack_handler_slots cv_perf)) cv_prog)))))) (cv$Num 0))
      (cv$Num 0) -/
def cv_word_to_stack_PopHandler (cv_perf : cv) (cv_v : cv) (cv_prog : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv.Pair (cv.Num 6)
        (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair (cv_fst cv_v) (cv.Num 2)))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 11) (cv_fst cv_v)))
              (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 24) (cv_word_to_stack_handler_slots cv_perf)) cv_prog))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv.
    cv_word_to_stack_perf_call_suffix cv =
    cv_stackLang_list_Seq
      (cv$Pair
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 3)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_word_to_stack_perf_rbp (cv$Num 0))
                     (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0)) (cv$Num 0))))))
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0))
                           (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 16))))))))
            (cv$Num 0))) -/
def cv_word_to_stack_perf_call_suffix (cv : HOL.cv) : HOL.cv :=
  cv_stackLang_list_Seq
    (HOL.cv.Pair
      (HOL.cv.Pair (HOL.cv.Num 1)
        (HOL.cv.Pair (HOL.cv.Num 3)
          (HOL.cv.Pair (HOL.cv.Num 0)
            (HOL.cv.Pair (cv_word_to_stack_perf_rbp (HOL.cv.Num 0))
              (HOL.cv.Pair (cv_word_to_stack_perf_rsp (HOL.cv.Num 0)) (HOL.cv.Num 0))))))
      (HOL.cv.Pair
        (HOL.cv.Pair (HOL.cv.Num 1)
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair (HOL.cv.Num 0)
              (HOL.cv.Pair (HOL.cv.Num 0)
                (HOL.cv.Pair (cv_word_to_stack_perf_rsp (HOL.cv.Num 0))
                  (HOL.cv.Pair (cv_word_to_stack_perf_rsp (HOL.cv.Num 0))
                    (HOL.cv.Pair (HOL.cv.Num 1) (HOL.cv.Num 16))))))))
        (HOL.cv.Num 0)))

/- HOL4: ∀cv_l1 cv_l2 cv_k.
    cv_word_to_stack_perf_call_prefix cv_l1 cv_l2 cv_k =
    cv_stackLang_list_Seq
      (cv$Pair (cv$Pair (cv$Num 18) (cv$Pair cv_k (cv$Pair cv_l1 cv_l2)))
         (cv$Pair
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv$Num 4)
                     (cv$Pair cv_k (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0)) (cv_int_neg (cv$Num 8)))))))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv_word_to_stack_perf_rbp (cv$Num 0))
                           (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0)) (cv_int_neg (cv$Num 16)))))))
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0))
                                 (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 16))))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv$Num 2)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 3)
                                 (cv$Pair (cv_word_to_stack_perf_rbp (cv$Num 0))
                                    (cv$Pair (cv_word_to_stack_perf_rsp (cv$Num 0))
                                       (cv$Pair (cv$Num 0) (cv_word_to_stack_perf_rsp (cv$Num 0))))))))) (cv$Num 0)))))) -/
def cv_word_to_stack_perf_call_prefix (cv_l1 : cv) (cv_l2 : cv) (cv_k : cv) : cv :=
  cv_stackLang_list_Seq
    (cv.Pair (cv.Pair (cv.Num 18) (cv.Pair cv_k (cv.Pair cv_l1 cv_l2)))
      (cv.Pair
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv.Num 4)
              (cv.Pair cv_k (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0)) (cv_int_neg (cv.Num 8)))))))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv_word_to_stack_perf_rbp (cv.Num 0))
                  (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0)) (cv_int_neg (cv.Num 16)))))))
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0))
                      (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 16))))))))
            (cv.Pair
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv_word_to_stack_perf_rbp (cv.Num 0))
                        (cv.Pair (cv_word_to_stack_perf_rsp (cv.Num 0))
                          (cv.Pair (cv.Num 0) (cv_word_to_stack_perf_rsp (cv.Num 0)))))))))
              (cv.Num 0))))))

/- HOL4: ∀cv_k cv_vs. cv_word_to_stack_num_stack_ret cv_k cv_vs = cv_sub (cv_add (cv_LENGTH cv_vs) (cv$Num 1)) cv_k -/
def cv_word_to_stack_num_stack_ret (cv_k : cv) (cv_vs : cv) : cv :=
  cv_sub (cv_add (cv_LENGTH cv_vs) (cv.Num 1)) cv_k

/- HOL4: ∀cv_n cv_k cv_f.
    cv_word_to_stack_copy_ret_aux cv_k cv_f cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (let
         cv0 = cv_sub cv_n (cv$Num 1)
       in
         cv_stackLang_list_Seq
           (cv$Pair (cv$Pair (cv$Num 27) (cv$Pair cv_k cv0))
              (cv$Pair (cv$Pair (cv$Num 25) (cv$Pair cv_k (cv_add cv0 cv_f)))
                 (cv$Pair (cv_word_to_stack_copy_ret_aux cv_k cv_f cv0) (cv$Num 0))))) (cv$Num 0) -/
def cv_word_to_stack_copy_ret_aux (cv_k : cv) (cv_f : cv) (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (let cv0 := cv_sub cv_n (cv.Num 1);
    cv_stackLang_list_Seq
      (cv.Pair (cv.Pair (cv.Num 27) (cv.Pair cv_k cv0))
        (cv.Pair (cv.Pair (cv.Num 25) (cv.Pair cv_k (cv_add cv0 cv_f)))
          (cv.Pair (cv_word_to_stack_copy_ret_aux cv_k cv_f cv0) (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: ∀cv_perf cv_is_handle cv_v cv_vs cv_kont.
    cv_word_to_stack_copy_ret cv_perf cv_is_handle cv_v cv_vs cv_kont =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (let
            cv0 = cv_word_to_stack_num_stack_ret (cv_fst cv_v) cv_vs
          in
            cv_if (cv_lt (cv$Num 0) cv0)
              (cv$Pair (cv$Num 6)
                 (cv$Pair
                    (cv_word_to_stack_copy_ret_aux (cv_fst cv_v)
                       (cv_if cv_is_handle (cv_add (cv_fst (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf))
                          (cv_fst (cv_snd cv_v))) cv0) (cv_word_to_stack_SeqStackFree cv0 cv_kont))) cv_kont) (cv$Num 0))
      (cv$Num 0) -/
def cv_word_to_stack_copy_ret (cv_perf : cv) (cv_is_handle : cv) (cv_v : cv) (cv_vs : cv) (cv_kont : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (let cv0 := cv_word_to_stack_num_stack_ret (cv_fst cv_v) cv_vs;
      cv_if (cv_lt (cv.Num 0) cv0)
        (cv.Pair (cv.Num 6)
          (cv.Pair
            (cv_word_to_stack_copy_ret_aux (cv_fst cv_v)
              (cv_if cv_is_handle (cv_add (cv_fst (cv_snd cv_v)) (cv_word_to_stack_handler_slots cv_perf))
                (cv_fst (cv_snd cv_v)))
              cv0)
            (cv_word_to_stack_SeqStackFree cv0 cv_kont)))
        cv_kont)
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_to_stack_chunk_to_bits cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_mul (cv$Num 2) (cv_word_to_stack_chunk_to_bits (cv_snd cv_v))
          in
            cv_if (cv_fst (cv_fst cv_v)) (cv_add cv0 (cv$Num 1)) cv0) (cv$Num 0)) (cv$Num 1) -/
def cv_word_to_stack_chunk_to_bits (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (let cv0 := cv_mul (cv.Num 2) (cv_word_to_stack_chunk_to_bits (cv_snd cv_v));
      cv_if (cv_fst (cv_fst cv_v)) (cv_add cv0 (cv.Num 1)) cv0)
      (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_bits cv_ws.
    cv_word_to_stack_chunk_to_bitmap cv_bits cv_ws =
    cv$Pair (cv_word_to_stack_chunk_to_bits cv_ws) (cv_MAP_lam_pair_CASE_lam_lam_Num_ cv_ws cv_bits) -/
def cv_word_to_stack_chunk_to_bitmap (cv_bits : cv) (cv_ws : cv) : cv :=
  cv.Pair (cv_word_to_stack_chunk_to_bits cv_ws) (cv_MAP_lam_pair_CASE_lam_lam_Num_ cv_ws cv_bits)

/- HOL4: ∀cv_ws_len cv_ws cv_bits.
    cv_word_to_stack_const_words_to_bitmap cv_bits cv_ws cv_ws_len =
    cv_if
      (cv_if (cv_lt cv_ws_len (cv_sub cv_bits (cv$Num 1))) (cv$Num 1) (cv_eq (cv_sub cv_bits (cv$Num 1)) (cv$Num 0)))
      (cv_word_to_stack_chunk_to_bitmap cv_bits cv_ws)
      (let
         cv0 = cv_TAKE (cv_sub cv_bits (cv$Num 1)) cv_ws;
         cv1 = cv_DROP (cv_sub cv_bits (cv$Num 1)) cv_ws
       in
         cv_APPEND (cv_word_to_stack_chunk_to_bitmap cv_bits cv0)
           (cv_word_to_stack_const_words_to_bitmap cv_bits cv1 (cv_sub cv_ws_len (cv_sub cv_bits (cv$Num 1))))) -/
def cv_word_to_stack_const_words_to_bitmap : cv → cv → cv → cv
  | cv_bits, cv_ws, cv_ws_len =>
    if h :
        c2b
          (cv_if (cv_lt cv_ws_len (cv_sub cv_bits (cv.Num 1))) (cv.Num 1)
            (cv_eq (cv_sub cv_bits (cv.Num 1)) (cv.Num 0))) then
      cv_word_to_stack_chunk_to_bitmap cv_bits cv_ws
    else
      let cv0 := cv_TAKE (cv_sub cv_bits (cv.Num 1)) cv_ws;
      let cv1 := cv_DROP (cv_sub cv_bits (cv.Num 1)) cv_ws;
      cv_APPEND (cv_word_to_stack_chunk_to_bitmap cv_bits cv0)
        (cv_word_to_stack_const_words_to_bitmap cv_bits cv1 (cv_sub cv_ws_len (cv_sub cv_bits (cv.Num 1))))
  termination_by _ _ n => cvp n + c2n n
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_v cv_args cv_kf.
    cv_word_to_stack_call_dest cv_v cv_args cv_kf =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_snd cv_v)))
      (cv_if (cv_lt (cv$Num 0) (cv_LENGTH cv_args))
         (let
            cv0 = cv_word_to_stack_wReg2 (cv_LAST cv_args) cv_kf
          in
            cv_if (cv_ispair cv0)
              (cv$Pair (cv_word_to_stack_wStackLoad (cv_fst cv0) (cv$Num 0)) (cv$Pair (cv$Num 1) (cv_snd cv0)))
              (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 5)))) -/
def cv_word_to_stack_call_dest (cv_v : cv) (cv_args : cv) (cv_kf : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_snd cv_v)))
    (cv_if (cv_lt (cv.Num 0) (cv_LENGTH cv_args))
      (let cv0 := cv_word_to_stack_wReg2 (cv_LAST cv_args) cv_kf;
      cv_if (cv_ispair cv0)
        (cv.Pair (cv_word_to_stack_wStackLoad (cv_fst cv0) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv_snd cv0))) (cv.Num 0))
      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 5))))

/- HOL4: ∀cv_p1 cv_p2.
    cv_word_simp_SmartSeq cv_p1 cv_p2 = cv_if (cv_eq cv_p1 (cv$Num 0)) cv_p2 (cv$Pair (cv$Num 9) (cv$Pair cv_p1 cv_p2)) -/
def cv_word_simp_SmartSeq (cv_p1 : cv) (cv_p2 : cv) : cv :=
  cv_if (cv_eq cv_p1 (cv.Num 0)) cv_p2 (cv.Pair (cv.Num 9) (cv.Pair cv_p1 cv_p2))

/- HOL4: ∀cv_v. cv_word_simp_all_names cv_v = cv_if (cv_ispair cv_v) (cv_union (cv_fst cv_v) (cv_snd cv_v)) (cv$Num 0) -/
def cv_word_simp_all_names (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_union (cv_fst cv_v) (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_op cv_ws.
    cv_word_simp_int_op cv_op cv_ws =
    (let
       cv0 = cv$Pair cv_op cv_ws
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
               (cv_if (cv_lt (cv$Num 3) (cv_fst cv0))
                  (cv$Pair (cv$Num 1) (cv_FOLDR_int_xor_int_of_num_0 (cv_snd cv0) (cv$Num 0)))
                  (cv$Pair (cv$Num 1) (cv_FOLDR_int_or_int_of_num_0 (cv_snd cv0) (cv$Num 0))))
               (cv$Pair (cv$Num 1) (cv_FOLDR_int_and_int_neg_int_of_n (cv_snd cv0) (cv_int_neg (cv$Num 1)))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
               (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0)
                        (cv$Pair (cv$Num 1)
                           (cv_int_add (cv_fst (cv_snd cv0)) (cv_int_neg (cv_fst (cv_snd (cv_snd cv0))))))) (cv$Num 0))
                  (cv$Num 0)) (cv$Pair (cv$Num 1) (cv_FOLDR_int_add_int_of_num_0 (cv_snd cv0) (cv$Num 0))))) (cv$Num 0)) -/
def cv_word_simp_int_op (cv_op : cv) (cv_ws : cv) : cv :=
  let cv0 := cv.Pair cv_op cv_ws;
  cv_if (cv_ispair cv0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv0))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv0))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv0))
          (cv.Pair (cv.Num 1) (cv_FOLDR_int_xor_int_of_num_0 (cv_snd cv0) (cv.Num 0)))
          (cv.Pair (cv.Num 1) (cv_FOLDR_int_or_int_of_num_0 (cv_snd cv0) (cv.Num 0))))
        (cv.Pair (cv.Num 1) (cv_FOLDR_int_and_int_neg_int_of_n (cv_snd cv0) (cv_int_neg (cv.Num 1)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0)
              (cv.Pair (cv.Num 1) (cv_int_add (cv_fst (cv_snd cv0)) (cv_int_neg (cv_fst (cv_snd (cv_snd cv0)))))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv_FOLDR_int_add_int_of_num_0 (cv_snd cv0) (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_i. cv_word_simp_int_unsigned cv_bits cv_i = cv_int_mod cv_i (cv_exp (cv$Num 2) cv_bits) -/
def cv_word_simp_int_unsigned (cv_bits : cv) (cv_i : cv) : cv := cv_int_mod cv_i (cv_exp (cv.Num 2) cv_bits)

/- HOL4: ∀cv_bits cv_i.
    cv_word_simp_int_signed cv_bits cv_i =
    (let
       cv0 = cv_word_simp_int_unsigned cv_bits cv_i
     in
       cv_if (cv_int_lt cv0 (cv_exp (cv$Num 2) (cv_sub cv_bits (cv$Num 1)))) cv0
         (cv_int_add cv0 (cv_int_neg (cv_exp (cv$Num 2) cv_bits)))) -/
def cv_word_simp_int_signed (cv_bits : cv) (cv_i : cv) : cv :=
  let cv0 := cv_word_simp_int_unsigned cv_bits cv_i;
  cv_if (cv_int_lt cv0 (cv_exp (cv.Num 2) (cv_sub cv_bits (cv.Num 1)))) cv0
    (cv_int_add cv0 (cv_int_neg (cv_exp (cv.Num 2) cv_bits)))

/- HOL4: ∀cv_bits cv_sh cv_i cv_j.
    cv_word_simp_int_sh cv_bits cv_sh cv_i cv_j =
    (let
       cv0 = cv_abs (cv_word_simp_int_unsigned cv_bits cv_j)
     in
       cv_if (cv_sub cv0 (cv$Num 0))
         (cv_if (cv_sub (cv$Num 1) (cv_lt cv0 cv_bits)) (cv$Num 0)
            (let
               cv1 = cv_exp (cv$Num 2) cv0
             in
               cv_if (cv_lt (cv$Num 1) cv_sh)
                 (cv_if (cv_lt (cv$Num 2) cv_sh)
                    (let
                       cv2 = cv_word_simp_int_unsigned cv_bits cv_i
                     in
                       cv$Pair (cv$Num 1)
                         (cv_int_add (cv_int_div cv2 cv1)
                            (cv_int_mul (cv_int_mod cv2 cv1) (cv_exp (cv$Num 2) (cv_sub cv_bits cv0)))))
                    (cv$Pair (cv$Num 1) (cv_int_div (cv_word_simp_int_signed cv_bits cv_i) cv1)))
                 (cv_if (cv_lt (cv$Num 0) cv_sh)
                    (cv$Pair (cv$Num 1) (cv_int_div (cv_word_simp_int_unsigned cv_bits cv_i) cv1))
                    (cv$Pair (cv$Num 1) (cv_int_mul cv_i cv1))))) (cv$Pair (cv$Num 1) cv_i)) -/
def cv_word_simp_int_sh (cv_bits : cv) (cv_sh : cv) (cv_i : cv) (cv_j : cv) : cv :=
  let cv0 := cv_abs (cv_word_simp_int_unsigned cv_bits cv_j);
  cv_if (cv_sub cv0 (cv.Num 0))
    (cv_if (cv_sub (cv.Num 1) (cv_lt cv0 cv_bits)) (cv.Num 0)
      (let cv1 := cv_exp (cv.Num 2) cv0;
      cv_if (cv_lt (cv.Num 1) cv_sh)
        (cv_if (cv_lt (cv.Num 2) cv_sh)
          (let cv2 := cv_word_simp_int_unsigned cv_bits cv_i;
          cv.Pair (cv.Num 1)
            (cv_int_add (cv_int_div cv2 cv1)
              (cv_int_mul (cv_int_mod cv2 cv1) (cv_exp (cv.Num 2) (cv_sub cv_bits cv0)))))
          (cv.Pair (cv.Num 1) (cv_int_div (cv_word_simp_int_signed cv_bits cv_i) cv1)))
        (cv_if (cv_lt (cv.Num 0) cv_sh) (cv.Pair (cv.Num 1) (cv_int_div (cv_word_simp_int_unsigned cv_bits cv_i) cv1))
          (cv.Pair (cv.Num 1) (cv_int_mul cv_i cv1)))))
    (cv.Pair (cv.Num 1) cv_i)

/- HOL4: ∀cv_v.
    cv_word_simp_strip_const cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v))) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v))) (cv$Num 0)
            (cv_if (cv_ispair (cv_fst cv_v))
               (let
                  cv0 = cv_word_simp_strip_const (cv_snd cv_v)
                in
                  cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd (cv_fst cv_v)) (cv_snd cv0))) (cv$Num 0))
               (cv$Num 0)))) (cv$Pair (cv$Num 1) (cv$Num 0)) -/
def cv_word_simp_strip_const (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v))) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v))) (cv.Num 0)
        (cv_if (cv_ispair (cv_fst cv_v))
          (let cv0 := cv_word_simp_strip_const (cv_snd cv_v);
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd (cv_fst cv_v)) (cv_snd cv0))) (cv.Num 0))
          (cv.Num 0))))
    (cv.Pair (cv.Num 1) (cv.Num 0))

/- HOL4: (∀cv_v cv_cs cv_bits.
     cv_word_simp_const_fp_exp cv_bits cv_v cv_cs =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (let
                cv0 = cv_word_simp_const_fp_exp cv_bits (cv_fst (cv_snd (cv_snd cv_v))) cv_cs;
                cv1 = cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs
              in
                cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
                  (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
                     (cv_if (cv_ispair cv0)
                        (cv_if (cv_lt (cv$Num 2) (cv_fst cv1))
                           (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst cv1))
                              (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1)))
                              (cv_if (cv_ispair cv1)
                                 (let
                                    cv2 = cv_word_simp_int_sh cv_bits (cv_fst (cv_snd cv_v)) (cv_snd cv0) (cv_snd cv1)
                                  in
                                    cv_if (cv_ispair cv2) (cv$Pair (cv$Num 0) (cv_snd cv2))
                                      (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 cv1))))
                                 (cv$Num 0)))) (cv$Num 0))))
             (let
                cv0 = cv_backend_cv_const_fp_exp_list cv_bits (cv_snd (cv_snd cv_v)) cv_cs;
                cv1 = cv_word_simp_strip_const cv0
              in
                cv_if (cv_ispair cv1)
                  (let
                     cv2 = cv_word_simp_int_op (cv_fst (cv_snd cv_v)) (cv_snd cv1)
                   in
                     cv_if (cv_ispair cv2) (cv$Pair (cv$Num 0) (cv_snd cv2))
                       (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_MAP_Const (cv_snd cv1)))))
                  (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) cv0)))) (cv$Pair (cv$Num 3) (cv_snd cv_v)))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv_snd cv_v))
             (let
                cv0 = cv_lookup (cv_snd cv_v) cv_cs
              in
                cv_if (cv_ispair cv0) (cv$Pair (cv$Num 0) (cv_snd cv0)) (cv$Pair (cv$Num 1) (cv_snd cv_v))))
          (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)))) ∧
  ∀cv_v cv_cs cv_bits.
    cv_backend_cv_const_fp_exp_list cv_bits cv_v cv_cs =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_word_simp_const_fp_exp cv_bits (cv_fst cv_v) cv_cs)
         (cv_backend_cv_const_fp_exp_list cv_bits (cv_snd cv_v) cv_cs)) (cv$Num 0) -/
mutual
def cv_word_simp_const_fp_exp : cv → cv → cv → cv
  | cv_bits, cv_v, cv_cs =>
    if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 := cv_word_simp_const_fp_exp cv_bits (cv_fst (cv_snd (cv_snd cv_v))) cv_cs;
          let cv1 := cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs;
          cv_if (cv_lt (cv.Num 2) (cv_fst cv0)) (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst cv0)) (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1)))
              (cv_if (cv_ispair cv0)
                (cv_if (cv_lt (cv.Num 2) (cv_fst cv1))
                  (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1)))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst cv1))
                    (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1)))
                    (cv_if (cv_ispair cv1)
                      (let cv2 := cv_word_simp_int_sh cv_bits (cv_fst (cv_snd cv_v)) (cv_snd cv0) (cv_snd cv1);
                      cv_if (cv_ispair cv2) (cv.Pair (cv.Num 0) (cv_snd cv2))
                        (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 cv1))))
                      (cv.Num 0))))
                (cv.Num 0)))
        else
          let cv0 := cv_backend_cv_const_fp_exp_list cv_bits (cv_snd (cv_snd cv_v)) cv_cs;
          let cv1 := cv_word_simp_strip_const cv0;
          cv_if (cv_ispair cv1)
            (let cv2 := cv_word_simp_int_op (cv_fst (cv_snd cv_v)) (cv_snd cv1);
            cv_if (cv_ispair cv2) (cv.Pair (cv.Num 0) (cv_snd cv2))
              (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_MAP_Const (cv_snd cv1)))))
            (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) cv0))
      else cv.Pair (cv.Num 3) (cv_snd cv_v)
    else
      cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v))
          (let cv0 := cv_lookup (cv_snd cv_v) cv_cs;
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 0) (cv_snd cv0)) (cv.Pair (cv.Num 1) (cv_snd cv_v))))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_backend_cv_const_fp_exp_list : cv → cv → cv → cv
  | cv_bits, cv_v, cv_cs =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_word_simp_const_fp_exp cv_bits (cv_fst cv_v) cv_cs)
        (cv_backend_cv_const_fp_exp_list cv_bits (cv_snd cv_v) cv_cs)
    else cv.Num 0
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_v.
    cv_word_simp_cmp_symmetric cv_v =
    cv_if (cv_lt (cv$Num 3) cv_v)
      (cv_if (cv_lt (cv$Num 5) cv_v) (cv$Num 0) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 0) (cv$Num 1)))
      (cv_if (cv_lt (cv$Num 1) cv_v) (cv$Num 0) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 0) (cv$Num 1))) -/
def cv_word_simp_cmp_symmetric (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_v)
    (cv_if (cv_lt (cv.Num 5) cv_v) (cv.Num 0) (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 0) (cv.Num 1)))
    (cv_if (cv_lt (cv.Num 1) cv_v) (cv.Num 0) (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 0) (cv.Num 1)))

/- HOL4: ∀cv_v cv_cs.
    cv_word_simp_get_var_imm_cs cv_v cv_cs =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v) (cv_lookup (cv_snd cv_v) cv_cs) (cv$Num 0)) -/
def cv_word_simp_get_var_imm_cs (cv_v : cv) (cv_cs : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_ispair cv_v) (cv_lookup (cv_snd cv_v) cv_cs) (cv.Num 0))

/- HOL4: ∀cv_cmp cv_lhs cv_rhs cv_cs.
    cv_word_simp_const_fp_if_args cv_cmp cv_lhs cv_rhs cv_cs =
    (let
       cv0 = cv_word_simp_get_var_imm_cs cv_rhs cv_cs
     in
       cv_if (cv_ispair cv0) (cv$Pair cv_lhs (cv$Pair (cv$Num 1) (cv_snd cv0)))
         (let
            cv1 = cv$Pair (cv_lookup cv_lhs cv_cs) cv_rhs
          in
            cv_if (cv_ispair cv1)
              (cv_if (cv_ispair (cv_fst cv1))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv1))) (cv$Pair cv_lhs cv_rhs)
                    (cv_if (cv_ispair (cv_snd cv1))
                       (cv_if (cv_word_simp_cmp_symmetric cv_cmp)
                          (cv$Pair (cv_snd (cv_snd cv1)) (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv1))))
                          (cv$Pair cv_lhs cv_rhs)) (cv$Num 0))) (cv$Pair cv_lhs cv_rhs)) (cv$Num 0))) -/
def cv_word_simp_const_fp_if_args (cv_cmp : cv) (cv_lhs : cv) (cv_rhs : cv) (cv_cs : cv) : cv :=
  let cv0 := cv_word_simp_get_var_imm_cs cv_rhs cv_cs;
  cv_if (cv_ispair cv0) (cv.Pair cv_lhs (cv.Pair (cv.Num 1) (cv_snd cv0)))
    (let cv1 := cv.Pair (cv_lookup cv_lhs cv_cs) cv_rhs;
    cv_if (cv_ispair cv1)
      (cv_if (cv_ispair (cv_fst cv1))
        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv1))) (cv.Pair cv_lhs cv_rhs)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv_if (cv_word_simp_cmp_symmetric cv_cmp)
              (cv.Pair (cv_snd (cv_snd cv1)) (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv1)))) (cv.Pair cv_lhs cv_rhs))
            (cv.Num 0)))
        (cv.Pair cv_lhs cv_rhs))
      (cv.Num 0))

/- HOL4: ∀cv_bits cv_v cv_cs.
    cv_word_simp_const_fp_inst_cs cv_bits cv_v cv_cs =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_v))) cv_cs
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v))) cv_cs
                        (cv_if (cv_eq cv_bits (cv$Num 64)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                           (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))))) cv_cs)
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) cv_cs
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) cv_cs
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                        (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v))) cv_cs
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                     cv_cs) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs))
                        (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
                     (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
                  (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs))
                     (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs)
                     (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs)
                        (cv$Num 0))))) (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))) cv_cs -/
def cv_word_simp_const_fp_inst_cs (cv_bits : cv) (cv_v : cv) (cv_cs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_v))) cv_cs
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v))) cv_cs
                (cv_if (cv_eq cv_bits (cv.Num 64)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                  (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))))
            cv_cs)
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) cv_cs
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) cv_cs (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) cv_cs
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs) cv_cs)
            (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs))
                (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
              (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
            (cv_delete (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs))
              (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs)
              (cv_if (cv_ispair (cv_snd cv_v)) (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs) (cv.Num 0)))))
        (cv_delete (cv_fst (cv_snd cv_v)) cv_cs)))
    cv_cs

/- HOL4: ∀cv_v cv_cs.
    cv_word_simp_drop_consts cv_cs cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_lookup (cv_fst cv_v) cv_cs
       in
         cv_if (cv_ispair cv0)
           (cv_word_simp_SmartSeq (cv_word_simp_drop_consts cv_cs (cv_snd cv_v))
              (cv$Pair (cv$Num 3) (cv$Pair (cv_fst cv_v) (cv$Pair (cv$Num 0) (cv_snd cv0)))))
           (cv_word_simp_drop_consts cv_cs (cv_snd cv_v))) (cv$Num 0) -/
def cv_word_simp_drop_consts (cv_cs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_lookup (cv_fst cv_v) cv_cs;
    cv_if (cv_ispair cv0)
      (cv_word_simp_SmartSeq (cv_word_simp_drop_consts cv_cs (cv_snd cv_v))
        (cv.Pair (cv.Num 3) (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Num 0) (cv_snd cv0)))))
      (cv_word_simp_drop_consts cv_cs (cv_snd cv_v)))
    (cv.Num 0)

/- HOL4: ∀cv_bits cv_cmp cv_i cv_j.
    cv_word_simp_int_cmp cv_bits cv_cmp cv_i cv_j =
    (let
       cv0 = cv_word_simp_int_unsigned cv_bits cv_i;
       cv1 = cv_word_simp_int_unsigned cv_bits cv_j
     in
       cv_if (cv_lt (cv$Num 3) cv_cmp)
         (cv_if (cv_lt (cv$Num 5) cv_cmp)
            (cv_if (cv_lt (cv$Num 6) cv_cmp) (cv_sub (cv$Num 1) (cv_eq (cv_int_bitwise_int_and cv0 cv1) (cv$Num 0)))
               (cv_sub (cv$Num 1)
                  (cv_int_lt (cv_word_simp_int_signed cv_bits cv_i) (cv_word_simp_int_signed cv_bits cv_j))))
            (cv_if (cv_lt (cv$Num 4) cv_cmp) (cv_sub (cv$Num 1) (cv_int_lt cv0 cv1)) (cv_sub (cv$Num 1) (cv_eq cv0 cv1))))
         (cv_if (cv_lt (cv$Num 1) cv_cmp)
            (cv_if (cv_lt (cv$Num 2) cv_cmp) (cv_eq (cv_int_bitwise_int_and cv0 cv1) (cv$Num 0))
               (cv_int_lt (cv_word_simp_int_signed cv_bits cv_i) (cv_word_simp_int_signed cv_bits cv_j)))
            (cv_if (cv_lt (cv$Num 0) cv_cmp) (cv_int_lt cv0 cv1) (cv_eq cv0 cv1)))) -/
def cv_word_simp_int_cmp (cv_bits : cv) (cv_cmp : cv) (cv_i : cv) (cv_j : cv) : cv :=
  let cv0 := cv_word_simp_int_unsigned cv_bits cv_i;
  let cv1 := cv_word_simp_int_unsigned cv_bits cv_j;
  cv_if (cv_lt (cv.Num 3) cv_cmp)
    (cv_if (cv_lt (cv.Num 5) cv_cmp)
      (cv_if (cv_lt (cv.Num 6) cv_cmp) (cv_sub (cv.Num 1) (cv_eq (cv_int_bitwise_int_and cv0 cv1) (cv.Num 0)))
        (cv_sub (cv.Num 1) (cv_int_lt (cv_word_simp_int_signed cv_bits cv_i) (cv_word_simp_int_signed cv_bits cv_j))))
      (cv_if (cv_lt (cv.Num 4) cv_cmp) (cv_sub (cv.Num 1) (cv_int_lt cv0 cv1)) (cv_sub (cv.Num 1) (cv_eq cv0 cv1))))
    (cv_if (cv_lt (cv.Num 1) cv_cmp)
      (cv_if (cv_lt (cv.Num 2) cv_cmp) (cv_eq (cv_int_bitwise_int_and cv0 cv1) (cv.Num 0))
        (cv_int_lt (cv_word_simp_int_signed cv_bits cv_i) (cv_word_simp_int_signed cv_bits cv_j)))
      (cv_if (cv_lt (cv.Num 0) cv_cmp) (cv_int_lt cv0 cv1) (cv_eq cv0 cv1)))

/- HOL4: ∀cv_v cv_cs cv_bits.
    cv_word_simp_const_fp_loop cv_bits cv_v cv_cs =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair
                        (cv$Pair (cv$Num 25)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 7)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 cv_cs)
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 6)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 cv_cs))
                           (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 cv_cs)
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 cv_cs)))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 3)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                              (cv$Pair
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                                 (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))))))
                  (cv$Pair
                     (cv_word_simp_SmartSeq
                        (cv_word_simp_drop_consts cv_cs
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
                        (cv$Pair (cv$Num 23)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                     (cv_inter cv_cs (cv_word_simp_all_names (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs)
                     (cv$Pair
                        (cv_word_simp_SmartSeq
                           (cv_word_simp_drop_consts cv_cs
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 21)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                        (cv_delete (cv_fst (cv_snd cv_v))
                           (cv_filter_v_is_gc_const
                              (cv_inter cv_cs
                                 (cv_word_simp_all_names (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                  (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv$Pair
                        (cv$Pair (cv$Num 19)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                     (cv$Pair (cv$Pair (cv$Num 17) (cv_snd cv_v)) cv_cs))
                  (cv$Pair (cv$Pair (cv$Num 16) (cv_snd cv_v)) cv_cs))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs)
                     (cv$Pair (cv$Pair (cv$Num 14) (cv_snd cv_v)) cv_cs))
                  (cv$Pair
                     (cv$Pair (cv$Num 13)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv_delete (cv_fst (cv_snd cv_v))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv$Pair
                        (cv_word_simp_SmartSeq
                           (cv_word_simp_drop_consts cv_cs (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))
                           (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                        (cv_filter_v_is_gc_const (cv_inter cv_cs (cv_word_simp_all_names (cv_snd (cv_snd cv_v))))))
                     (cv$Pair
                        (cv$Pair (cv$Num 11)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair
                                 (cv_fst (cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))
                                 (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))
                  (let
                     cv0 =
                       cv$Pair (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                         (cv_word_simp_get_var_imm_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs)
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_fst cv0))
                          (cv_if (cv_ispair (cv_snd cv0))
                             (cv_if
                                (cv_word_simp_int_cmp cv_bits (cv_fst (cv_snd cv_v)) (cv_snd (cv_fst cv0))
                                   (cv_snd (cv_snd cv0)))
                                (cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                   cv_cs)
                                (cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                   cv_cs))
                             (let
                                cv1 =
                                  cv_word_simp_const_fp_if_args (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs
                              in
                                cv_if (cv_ispair cv1)
                                  (let
                                     cv2 =
                                       cv_word_simp_const_fp_loop cv_bits
                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                                   in
                                     cv_if (cv_ispair cv2)
                                       (let
                                          cv3 =
                                            cv_word_simp_const_fp_loop cv_bits
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                                        in
                                          cv_if (cv_ispair cv3)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 10)
                                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                                     (cv$Pair (cv_fst cv1)
                                                        (cv$Pair (cv_snd cv1) (cv$Pair (cv_fst cv2) (cv_fst cv3))))))
                                               (cv_sptree_inter_eq (cv_snd cv2) (cv_snd cv3))) (cv$Num 0)) (cv$Num 0))
                                  (cv$Num 0)))
                          (let
                             cv1 =
                               cv_word_simp_const_fp_if_args (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs
                           in
                             cv_if (cv_ispair cv1)
                               (let
                                  cv2 =
                                    cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                      cv_cs
                                in
                                  cv_if (cv_ispair cv2)
                                    (let
                                       cv3 =
                                         cv_word_simp_const_fp_loop cv_bits
                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                                     in
                                       cv_if (cv_ispair cv3)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 10)
                                               (cv$Pair (cv_fst (cv_snd cv_v))
                                                  (cv$Pair (cv_fst cv1)
                                                     (cv$Pair (cv_snd cv1) (cv$Pair (cv_fst cv2) (cv_fst cv3))))))
                                            (cv_sptree_inter_eq (cv_snd cv2) (cv_snd cv3))) (cv$Num 0)) (cv$Num 0))
                               (cv$Num 0))) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd cv_v)) cv_cs
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd cv_v)) (cv_snd cv0)
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                               (cv$Num 0)) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                                       (let
                                          cv0 =
                                            cv_FOLDR_delete_filter_v_is_gc_co (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                              (cv_filter_v_is_gc_const
                                                 (cv_inter cv_cs
                                                    (cv_word_simp_all_names
                                                       (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))));
                                          cv1 =
                                            cv_word_simp_const_fp_loop cv_bits
                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv0
                                        in
                                          cv_if (cv_ispair cv1)
                                            (cv$Pair
                                               (cv_word_simp_SmartSeq
                                                  (cv_word_simp_drop_consts cv_cs
                                                     (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                  (cv$Pair (cv$Num 8)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                                 (cv$Pair (cv_fst cv1)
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
                                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv_snd cv1))
                                            (cv$Num 0))
                                       (cv$Pair
                                          (cv_word_simp_SmartSeq
                                             (cv_word_simp_drop_consts cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                             (cv$Pair (cv$Num 8)
                                                (cv$Pair (cv_fst (cv_snd cv_v))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0)))
                                    (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair
                           (cv_word_simp_SmartSeq
                              (cv_word_simp_drop_consts cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv$Pair (cv$Num 8)
                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv_filter_v_is_gc_const cv_cs))))
                  (let
                     cv0 = cv_word_simp_const_fp_loop cv_bits (cv_snd cv_v) cv_cs
                   in
                     cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair
                        (cv$Pair (cv$Num 6)
                           (cv$Pair (cv_word_simp_const_fp_exp cv_bits (cv_fst (cv_snd cv_v)) cv_cs)
                              (cv_snd (cv_snd cv_v)))) cv_cs)
                     (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs))
                  (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_delete (cv_fst (cv_snd cv_v)) cv_cs)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd cv_v)) cv_cs
                      in
                        cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
                          (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) cv0))
                             (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                             (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) cv0))
                                (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                             (cv_if (cv_ispair cv0)
                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) cv0))
                                   (cv_insert (cv_fst (cv_snd cv_v)) (cv_snd cv0) cv_cs)) (cv$Num 0))))
                     (cv$Pair (cv$Pair (cv$Num 2) (cv_snd cv_v))
                        (cv_word_simp_const_fp_inst_cs cv_bits (cv_snd cv_v) cv_cs)))
                  (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_word_simp_const_fp_move_cs (cv_snd (cv_snd cv_v)) cv_cs cv_cs))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 18) cv_cs) (cv$Pair (cv$Num 0) cv_cs)) -/
def cv_word_simp_const_fp_loop : cv → cv → cv → cv
  | cv_bits, cv_v, cv_cs =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv.Pair
                  (cv.Pair (cv.Num 25)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
                    (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 7)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        cv_cs)
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 6)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        cv_cs))
                    (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        cv_cs)
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        cv_cs)))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 3)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 2)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)))
                    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                      (cv.Pair
                        (cv.Pair (cv.Num 24)
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd (cv_snd cv_v))) cv_cs))))
                        (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))))))
              (cv.Pair
                (cv_word_simp_SmartSeq
                  (cv_word_simp_drop_consts cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))))))
                  (cv.Pair (cv.Num 23)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                (cv_inter cv_cs (cv_word_simp_all_names (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs)
                (cv.Pair
                  (cv_word_simp_SmartSeq
                    (cv_word_simp_drop_consts cv_cs
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)))))))
                    (cv.Pair (cv.Num 21)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                  (cv_delete (cv_fst (cv_snd cv_v))
                    (cv_filter_v_is_gc_const
                      (cv_inter cv_cs
                        (cv_word_simp_all_names (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
              (cv.Pair (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv.Pair
                  (cv.Pair (cv.Num 19)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v))) cv_cs))
                (cv.Pair (cv.Pair (cv.Num 17) (cv_snd cv_v)) cv_cs))
              (cv.Pair (cv.Pair (cv.Num 16) (cv_snd cv_v)) cv_cs))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs)
                (cv.Pair (cv.Pair (cv.Num 14) (cv_snd cv_v)) cv_cs))
              (cv.Pair
                (cv.Pair (cv.Num 13)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv_delete (cv_fst (cv_snd cv_v))
                  (cv_delete (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_delete (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs)))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv.Pair
                  (cv_word_simp_SmartSeq (cv_word_simp_drop_consts cv_cs (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))
                    (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv_filter_v_is_gc_const (cv_inter cv_cs (cv_word_simp_all_names (cv_snd (cv_snd cv_v)))))
              else
                cv.Pair
                  (cv.Pair (cv.Num 11)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))
                        (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Num 0)
            else
              let cv0 :=
                cv.Pair (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_cs)
                  (cv_word_simp_get_var_imm_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs);
              if h : c2b (cv_ispair cv0) then
                if h : c2b (cv_ispair (cv_fst cv0)) then
                  if h : c2b (cv_ispair (cv_snd cv0)) then
                    if h :
                        c2b
                          (cv_word_simp_int_cmp cv_bits (cv_fst (cv_snd cv_v)) (cv_snd (cv_fst cv0))
                            (cv_snd (cv_snd cv0))) then
                      cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                    else cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                  else
                    let cv1 :=
                      cv_word_simp_const_fp_if_args (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs;
                    if h : c2b (cv_ispair cv1) then
                      let cv2 :=
                        cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
                      if h : c2b (cv_ispair cv2) then
                        let cv3 :=
                          cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
                        cv_if (cv_ispair cv3)
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair (cv_fst (cv_snd cv_v))
                                (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv.Pair (cv_fst cv2) (cv_fst cv3))))))
                            (cv_sptree_inter_eq (cv_snd cv2) (cv_snd cv3)))
                          (cv.Num 0)
                      else cv.Num 0
                    else cv.Num 0
                else
                  let cv1 :=
                    cv_word_simp_const_fp_if_args (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_cs;
                  if h : c2b (cv_ispair cv1) then
                    let cv2 := cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
                    if h : c2b (cv_ispair cv2) then
                      let cv3 :=
                        cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
                      cv_if (cv_ispair cv3)
                        (cv.Pair
                          (cv.Pair (cv.Num 10)
                            (cv.Pair (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv.Pair (cv_fst cv2) (cv_fst cv3))))))
                          (cv_sptree_inter_eq (cv_snd cv2) (cv_snd cv3)))
                        (cv.Num 0)
                    else cv.Num 0
                  else cv.Num 0
              else cv.Num 0
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                let cv0 := cv_word_simp_const_fp_loop cv_bits (cv_fst (cv_snd cv_v)) cv_cs;
                if h : c2b (cv_ispair cv0) then
                  let cv1 := cv_word_simp_const_fp_loop cv_bits (cv_snd (cv_snd cv_v)) (cv_snd cv0);
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0)
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          if h : c2b (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)) then
                            let cv0 :=
                              cv_FOLDR_delete_filter_v_is_gc_co (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                (cv_filter_v_is_gc_const
                                  (cv_inter cv_cs
                                    (cv_word_simp_all_names (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))));
                            let cv1 :=
                              cv_word_simp_const_fp_loop cv_bits
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv0;
                            cv_if (cv_ispair cv1)
                              (cv.Pair
                                (cv_word_simp_SmartSeq
                                  (cv_word_simp_drop_consts cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv.Pair (cv.Num 8)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1)
                                        (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                            (cv.Pair (cv_fst cv1)
                                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                (cv_snd cv1))
                              (cv.Num 0)
                          else
                            cv.Pair
                              (cv_word_simp_SmartSeq
                                (cv_word_simp_drop_consts cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv.Pair (cv.Num 8)
                                  (cv.Pair (cv_fst (cv_snd cv_v))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                              (cv.Num 0)
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else
                  cv.Pair
                    (cv_word_simp_SmartSeq (cv_word_simp_drop_consts cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv_fst (cv_snd cv_v))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                    (cv_filter_v_is_gc_const cv_cs)
            else
              let cv0 := cv_word_simp_const_fp_loop cv_bits (cv_snd cv_v) cv_cs;
              cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair
                  (cv.Pair (cv.Num 6)
                    (cv.Pair (cv_word_simp_const_fp_exp cv_bits (cv_fst (cv_snd cv_v)) cv_cs) (cv_snd (cv_snd cv_v))))
                  cv_cs)
                (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_cs))
              (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv_delete (cv_fst (cv_snd cv_v)) cv_cs)))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (let cv0 := cv_word_simp_const_fp_exp cv_bits (cv_snd (cv_snd cv_v)) cv_cs;
                cv_if (cv_lt (cv.Num 2) (cv_fst cv0))
                  (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) cv0))
                    (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst cv0))
                    (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) cv0))
                      (cv_delete (cv_fst (cv_snd cv_v)) cv_cs))
                    (cv_if (cv_ispair cv0)
                      (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) cv0))
                        (cv_insert (cv_fst (cv_snd cv_v)) (cv_snd cv0) cv_cs))
                      (cv.Num 0))))
                (cv.Pair (cv.Pair (cv.Num 2) (cv_snd cv_v)) (cv_word_simp_const_fp_inst_cs cv_bits (cv_snd cv_v) cv_cs)))
              (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv_word_simp_const_fp_move_cs (cv_snd (cv_snd cv_v)) cv_cs cv_cs)))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 18) cv_cs) (cv.Pair (cv.Num 0) cv_cs)
  termination_by _ v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_bits cv_p. cv_word_simp_const_fp cv_bits cv_p = cv_fst (cv_word_simp_const_fp_loop cv_bits cv_p (cv$Num 0)) -/
def cv_word_simp_const_fp (cv_bits : cv) (cv_p : cv) : cv :=
  cv_fst (cv_word_simp_const_fp_loop cv_bits cv_p (cv.Num 0))

/- HOL4: ∀cv_p.
    cv_word_simp_dest_Raise_num cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_p)) (cv$Num 0) (cv_snd cv_p)) (cv$Num 0)))) (cv$Num 0))
      (cv$Num 0) -/
def cv_word_simp_dest_Raise_num (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p)) (cv_if (cv_lt (cv.Num 14) (cv_fst cv_p)) (cv.Num 0) (cv_snd cv_p))
            (cv.Num 0))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_p.
    cv_word_simp_is_simple cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p)) (cv_if (cv_lt (cv$Num 2) (cv_fst cv_p)) (cv$Num 1) (cv$Num 0))
                  (cv$Num 1))))) (cv$Num 1) -/
def cv_word_simp_is_simple (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p)) (cv_if (cv_lt (cv.Num 2) (cv_fst cv_p)) (cv.Num 1) (cv.Num 0))
            (cv.Num 1)))))
    (cv.Num 1)

/- HOL4: ∀cv_bits cv_N cv_p1 cv_interm cv_dummy cv_p2.
    cv_word_simp_try_if_hoist2 cv_bits cv_N cv_p1 cv_interm cv_dummy cv_p2 =
    cv_if (cv_sub cv_N (cv$Num 0))
      (cv_if (cv_ispair cv_p1)
         (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p1)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p1))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p1))
                  (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p1)) (cv$Num 0)
                     (let
                        cv0 =
                          cv_word_simp_dest_Raise_num
                            (cv_snd
                               (cv_word_simp_dest_Seq
                                  (cv_word_simp_const_fp cv_bits
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair
                                           (cv$Pair (cv$Num 9)
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                                           cv_dummy)))))
                      in
                        cv_if (cv_sub cv0 (cv$Num 0))
                          (let
                             cv1 =
                               cv_word_simp_dest_Raise_num
                                 (cv_snd
                                    (cv_word_simp_dest_Seq
                                       (cv_word_simp_const_fp cv_bits
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                                                cv_dummy)))))
                           in
                             cv_if (cv_sub (cv$Num 1) (cv_eq (cv_add cv0 cv1) (cv$Num 3))) (cv$Num 0)
                               (cv$Pair (cv$Num 1)
                                  (cv_word_simp_const_fp cv_bits
                                     (cv$Pair (cv$Num 10)
                                        (cv$Pair (cv_fst (cv_snd cv_p1))
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p1)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p1))))
                                                 (cv$Pair
                                                    (cv$Pair (cv$Num 9)
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 9)
                                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p1)))))
                                                                cv_interm)) cv_p2))
                                                    (cv$Pair (cv$Num 9)
                                                       (cv$Pair
                                                          (cv$Pair (cv$Num 9)
                                                             (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p1)))))
                                                                cv_interm)) cv_p2)))))))))) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p1))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p1))
                        (let
                           cv0 = cv_word_simp_dest_If (cv_snd (cv_snd cv_p1))
                         in
                           cv_if (cv_ispair cv0)
                             (cv_if (cv_ispair (cv_snd cv0))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                         (let
                                            cv1 =
                                              cv_word_simp_dest_Raise_num
                                                (cv_snd
                                                   (cv_word_simp_dest_Seq
                                                      (cv_word_simp_const_fp cv_bits
                                                         (cv$Pair (cv$Num 9)
                                                            (cv$Pair
                                                               (cv$Pair (cv$Num 9)
                                                                  (cv$Pair
                                                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                     cv_interm)) cv_dummy)))))
                                          in
                                            cv_if (cv_sub cv1 (cv$Num 0))
                                              (let
                                                 cv2 =
                                                   cv_word_simp_dest_Raise_num
                                                     (cv_snd
                                                        (cv_word_simp_dest_Seq
                                                           (cv_word_simp_const_fp cv_bits
                                                              (cv$Pair (cv$Num 9)
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 9)
                                                                       (cv$Pair
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          cv_interm)) cv_dummy)))))
                                               in
                                                 cv_if (cv_sub (cv$Num 1) (cv_eq (cv_add cv1 cv2) (cv$Num 3)))
                                                   (cv$Num 0)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv$Num 9)
                                                         (cv$Pair (cv_fst (cv_snd cv_p1))
                                                            (cv_word_simp_const_fp cv_bits
                                                               (cv$Pair (cv$Num 10)
                                                                  (cv$Pair (cv_fst (cv_snd cv0))
                                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                           (cv$Pair
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv_fst
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv0)))))
                                                                                          cv_interm)) cv_p2))
                                                                              (cv$Pair (cv$Num 9)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 9)
                                                                                       (cv$Pair
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd cv0)))))
                                                                                          cv_interm)) cv_p2))))))))))))
                                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                             (cv_if (cv_word_simp_is_simple (cv_snd (cv_snd cv_p1)))
                                (cv_word_simp_try_if_hoist2 cv_bits (cv_sub cv_N (cv$Num 1)) (cv_fst (cv_snd cv_p1))
                                   (cv$Pair (cv$Num 9) (cv$Pair (cv_snd (cv_snd cv_p1)) cv_interm)) cv_dummy cv_p2)
                                (cv$Num 0))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_word_simp_try_if_hoist2 (cv_bits : cv) (cv_N : cv) (cv_p1 : cv) (cv_interm : cv) (cv_dummy : cv) (cv_p2 : cv) : cv :=
  cv_if (cv_sub cv_N (cv.Num 0))
    (cv_if (cv_ispair cv_p1)
      (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p1)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p1))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p1))
            (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p1)) (cv.Num 0)
              (let cv0 :=
                cv_word_simp_dest_Raise_num
                  (cv_snd
                    (cv_word_simp_dest_Seq
                      (cv_word_simp_const_fp cv_bits
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 9) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                            cv_dummy)))));
              cv_if (cv_sub cv0 (cv.Num 0))
                (let cv1 :=
                  cv_word_simp_dest_Raise_num
                    (cv_snd
                      (cv_word_simp_dest_Seq
                        (cv_word_simp_const_fp cv_bits
                          (cv.Pair (cv.Num 9)
                            (cv.Pair
                              (cv.Pair (cv.Num 9)
                                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                              cv_dummy)))));
                cv_if (cv_sub (cv.Num 1) (cv_eq (cv_add cv0 cv1) (cv.Num 3))) (cv.Num 0)
                  (cv.Pair (cv.Num 1)
                    (cv_word_simp_const_fp cv_bits
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv_fst (cv_snd cv_p1))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_p1)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p1))))
                              (cv.Pair
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                                    cv_p2))
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p1))))) cv_interm))
                                    cv_p2))))))))))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p1))
              (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p1))
                (let cv0 := cv_word_simp_dest_If (cv_snd (cv_snd cv_p1));
                cv_if (cv_ispair cv0)
                  (cv_if (cv_ispair (cv_snd cv0))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                          (let cv1 :=
                            cv_word_simp_dest_Raise_num
                              (cv_snd
                                (cv_word_simp_dest_Seq
                                  (cv_word_simp_const_fp cv_bits
                                    (cv.Pair (cv.Num 9)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 9)
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) cv_interm))
                                        cv_dummy)))));
                          cv_if (cv_sub cv1 (cv.Num 0))
                            (let cv2 :=
                              cv_word_simp_dest_Raise_num
                                (cv_snd
                                  (cv_word_simp_dest_Seq
                                    (cv_word_simp_const_fp cv_bits
                                      (cv.Pair (cv.Num 9)
                                        (cv.Pair
                                          (cv.Pair (cv.Num 9)
                                            (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) cv_interm))
                                          cv_dummy)))));
                            cv_if (cv_sub (cv.Num 1) (cv_eq (cv_add cv1 cv2) (cv.Num 3))) (cv.Num 0)
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv.Num 9)
                                  (cv.Pair (cv_fst (cv_snd cv_p1))
                                    (cv_word_simp_const_fp cv_bits
                                      (cv.Pair (cv.Num 10)
                                        (cv.Pair (cv_fst (cv_snd cv0))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                        cv_interm))
                                                    cv_p2))
                                                (cv.Pair (cv.Num 9)
                                                  (cv.Pair
                                                    (cv.Pair (cv.Num 9)
                                                      (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                        cv_interm))
                                                    cv_p2))))))))))))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv_if (cv_word_simp_is_simple (cv_snd (cv_snd cv_p1)))
                    (cv_word_simp_try_if_hoist2 cv_bits (cv_sub cv_N (cv.Num 1)) (cv_fst (cv_snd cv_p1))
                      (cv.Pair (cv.Num 9) (cv.Pair (cv_snd (cv_snd cv_p1)) cv_interm)) cv_dummy cv_p2)
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0)))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv. cv_word_simp_rewrite_duplicate_if_max_reassoc cv = cv$Num 8 -/
def cv_word_simp_rewrite_duplicate_if_max_reassoc (cv : HOL.cv) : HOL.cv := HOL.cv.Num 8

/- HOL4: ∀cv_bits cv_p1 cv_p2.
    cv_word_simp_try_if_hoist1 cv_bits cv_p1 cv_p2 =
    (let
       cv0 = cv_word_simp_dest_If cv_p2
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (let
                     cv1 =
                       cv$Pair (cv$Num 10)
                         (cv$Pair (cv_fst (cv_snd cv0))
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                  (cv$Pair (cv$Pair (cv$Num 14) (cv$Num 1)) (cv$Pair (cv$Num 14) (cv$Num 2))))))
                   in
                     cv_word_simp_try_if_hoist2 cv_bits (cv_word_simp_rewrite_duplicate_if_max_reassoc (cv$Num 0)) cv_p1
                       (cv$Num 0) cv1 cv_p2) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_simp_try_if_hoist1 (cv_bits : cv) (cv_p1 : cv) (cv_p2 : cv) : cv :=
  let cv0 := cv_word_simp_dest_If cv_p2;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
          (let cv1 :=
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv0))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair (cv.Pair (cv.Num 14) (cv.Num 1)) (cv.Pair (cv.Num 14) (cv.Num 2))))));
          cv_word_simp_try_if_hoist2 cv_bits (cv_word_simp_rewrite_duplicate_if_max_reassoc (cv.Num 0)) cv_p1 (cv.Num 0)
            cv1 cv_p2)
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_p1.
    cv_word_simp_Seq_assoc cv_p1 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 25)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 24)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 19)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv_word_simp_SmartSeq cv_p1 (cv$Pair (cv$Num 17) (cv_snd cv_v))))
                  (cv_word_simp_SmartSeq cv_p1 (cv$Pair (cv$Num 16) (cv_snd cv_v))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_word_simp_SmartSeq cv_p1 (cv$Pair (cv$Num 14) (cv_snd cv_v))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 13)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 11)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_word_simp_Seq_assoc (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_simp_Seq_assoc (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_word_simp_Seq_assoc (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_word_simp_Seq_assoc (cv_word_simp_Seq_assoc cv_p1 (cv_fst (cv_snd cv_v)))
                        (cv_snd (cv_snd cv_v)))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 8)
                           (cv$Pair
                              (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                                 (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                      (cv$Pair
                                                         (cv_word_simp_Seq_assoc (cv$Num 0)
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                             (cv_if
                                                (cv_ispair
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                      (cv$Pair
                                                         (cv_word_simp_Seq_assoc (cv$Num 0)
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))))))
                  (cv_word_simp_SmartSeq cv_p1 (cv$Pair (cv$Num 7) (cv_word_simp_Seq_assoc (cv$Num 0) (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv_word_simp_SmartSeq cv_p1
                        (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_word_simp_SmartSeq cv_p1 (cv$Pair (cv$Num 2) (cv_snd cv_v))))
                  (cv_word_simp_SmartSeq cv_p1
                     (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv_word_simp_SmartSeq cv_p1 (cv$Num 18)) cv_p1) -/
def cv_word_simp_Seq_assoc : cv → cv → cv
  | cv_p1, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 25)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 24)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv_word_simp_SmartSeq cv_p1
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 21)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
              (cv_word_simp_SmartSeq cv_p1
                (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 19)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 17) (cv_snd cv_v))))
              (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 16) (cv_snd cv_v))))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 14) (cv_snd cv_v))))
              (cv_word_simp_SmartSeq cv_p1
                (cv.Pair (cv.Num 13)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              else
                cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 11)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_word_simp_Seq_assoc (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_snd (cv_snd (cv_snd cv_v))))))
            else
              cv_word_simp_SmartSeq cv_p1
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_word_simp_Seq_assoc (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_word_simp_Seq_assoc (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv_word_simp_Seq_assoc (cv_word_simp_Seq_assoc cv_p1 (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))
              else
                cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 8)
                    (cv.Pair
                      (if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                        if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                                cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                      (cv.Pair
                                        (cv_word_simp_Seq_assoc (cv.Num 0)
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                              else cv.Num 0
                            else cv.Num 0
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                if h :
                                    c2b
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                                  cv.Pair (cv.Num 1)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv.Pair
                                        (cv_word_simp_Seq_assoc (cv.Num 0)
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                        (cv.Pair
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                else cv.Num 0
                              else cv.Num 0
                            else cv.Num 0
                          else cv.Num 0)))))
            else cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 7) (cv_word_simp_Seq_assoc (cv.Num 0) (cv_snd cv_v)))
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv_word_simp_SmartSeq cv_p1
                  (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
              (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 2) (cv_snd cv_v))))
              (cv_word_simp_SmartSeq cv_p1 (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv_word_simp_SmartSeq cv_p1 (cv.Num 18)) cv_p1
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_p cv_bits.
    cv_word_simp_simp_duplicate_if cv_bits cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p)) cv_p
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p)) cv_p
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv_fst (cv_snd cv_p))
                           (cv$Pair (cv_word_simp_simp_duplicate_if cv_bits (cv_fst (cv_snd (cv_snd cv_p))))
                              (cv_snd (cv_snd (cv_snd cv_p)))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_p))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                              (cv$Pair
                                 (cv_word_simp_simp_duplicate_if cv_bits
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                 (cv_word_simp_simp_duplicate_if cv_bits
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                     (let
                        cv0 = cv_word_simp_simp_duplicate_if cv_bits (cv_fst (cv_snd cv_p));
                        cv1 = cv_word_simp_simp_duplicate_if cv_bits (cv_snd (cv_snd cv_p));
                        cv2 = cv_word_simp_try_if_hoist1 cv_bits cv0 cv1
                      in
                        cv_if (cv_ispair cv2) (cv_word_simp_Seq_assoc (cv$Num 0) (cv_snd cv2))
                          (cv$Pair (cv$Num 9) (cv$Pair cv0 cv1)))
                     (cv$Pair (cv$Num 8)
                        (cv$Pair
                           (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                                          (cv$Pair (cv$Num 1)
                                             (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                                   (cv$Pair
                                                      (cv_word_simp_simp_duplicate_if cv_bits
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                                                         (cv_snd
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))))
                                          (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                                          (cv_if
                                             (cv_ispair
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                                   (cv$Pair
                                                      (cv_word_simp_simp_duplicate_if cv_bits
                                                         (cv_fst
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                                                         (cv_snd
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))))
                  (cv$Pair (cv$Num 7) (cv_word_simp_simp_duplicate_if cv_bits (cv_snd cv_p))))) cv_p)) cv_p -/
def cv_word_simp_simp_duplicate_if (cv_bits : cv) (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p)) cv_p
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p)) cv_p
              (cv.Pair (cv.Num 11)
                (cv.Pair (cv_fst (cv_snd cv_p))
                  (cv.Pair (cv_word_simp_simp_duplicate_if cv_bits (cv_fst (cv_snd (cv_snd cv_p))))
                    (cv_snd (cv_snd (cv_snd cv_p)))))))
            (cv.Pair (cv.Num 10)
              (cv.Pair (cv_fst (cv_snd cv_p))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                    (cv.Pair (cv_word_simp_simp_duplicate_if cv_bits (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                      (cv_word_simp_simp_duplicate_if cv_bits (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
              (let cv0 := cv_word_simp_simp_duplicate_if cv_bits (cv_fst (cv_snd cv_p));
              let cv1 := cv_word_simp_simp_duplicate_if cv_bits (cv_snd (cv_snd cv_p));
              let cv2 := cv_word_simp_try_if_hoist1 cv_bits cv0 cv1;
              cv_if (cv_ispair cv2) (cv_word_simp_Seq_assoc (cv.Num 0) (cv_snd cv2))
                (cv.Pair (cv.Num 9) (cv.Pair cv0 cv1)))
              (cv.Pair (cv.Num 8)
                (cv.Pair
                  (cv_if (cv_ispair (cv_fst (cv_snd cv_p)))
                    (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                            (cv.Pair (cv.Num 1)
                              (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_p))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))
                                  (cv.Pair
                                    (cv_word_simp_simp_duplicate_if cv_bits
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p)))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_p))))))))))))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p)))))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                              (cv.Pair (cv.Num 1)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                                  (cv.Pair
                                    (cv_word_simp_simp_duplicate_if cv_bits
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))))))))
                              (cv.Num 0))
                            (cv.Num 0))
                          (cv.Num 0))
                        (cv.Num 0)))))))
            (cv.Pair (cv.Num 7) (cv_word_simp_simp_duplicate_if cv_bits (cv_snd cv_p)))))
        cv_p))
    cv_p

/- HOL4: ∀cv_bits cv_e.
    cv_word_simp_compile_exp cv_bits cv_e =
    (let
       cv0 = cv_word_simp_Seq_assoc (cv$Num 0) cv_e;
       cv1 = cv_word_simp_const_fp cv_bits cv0;
       cv2 = cv_word_simp_simp_duplicate_if cv_bits cv1;
       cv3 = cv_word_simp_push_out_if cv2
     in
       cv3) -/
def cv_word_simp_compile_exp (cv_bits : cv) (cv_e : cv) : cv :=
  let cv0 := cv_word_simp_Seq_assoc (cv.Num 0) cv_e;
  let cv1 := cv_word_simp_const_fp cv_bits cv0;
  let cv2 := cv_word_simp_simp_duplicate_if cv_bits cv1;
  let cv3 := cv_word_simp_push_out_if cv2;
  cv3

/- HOL4: ∀cv_v.
    cv_word_remove_remove_must_terminate cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair (cv$Num 25)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv$Pair (cv$Num 24)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv$Pair (cv$Num 23)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 21)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                  (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv$Pair (cv$Num 19)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv$Pair (cv$Num 17) (cv_snd cv_v))) (cv$Pair (cv$Num 16) (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 14) (cv_snd cv_v)))
                  (cv$Pair (cv$Num 13)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_word_remove_remove_must_terminate (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair
                                 (cv_word_remove_remove_must_terminate (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_word_remove_remove_must_terminate (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv_word_remove_remove_must_terminate (cv_fst (cv_snd cv_v)))
                           (cv_word_remove_remove_must_terminate (cv_snd (cv_snd cv_v)))))
                     (let
                        cv0 =
                          cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                            (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                 (cv$Pair
                                                    (cv_word_remove_remove_must_terminate
                                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                    (cv$Pair
                                                       (cv_fst
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0);
                        cv1 =
                          cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                     (cv$Pair (cv$Num 1)
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                           (cv$Pair
                                              (cv_word_remove_remove_must_terminate
                                                 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                              (cv$Pair
                                                 (cv_fst
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                 (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)
                      in
                        cv$Pair (cv$Num 8)
                          (cv$Pair cv0
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv1)))))
                  (cv_word_remove_remove_must_terminate (cv_snd cv_v))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 2) (cv_snd cv_v)))
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 18) (cv$Num 0)) -/
def cv_word_remove_remove_must_terminate : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv.Pair (cv.Num 25)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv.Pair (cv.Num 24)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv.Pair (cv.Num 23)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 21)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
              (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv.Pair (cv.Num 19)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 17) (cv_snd cv_v)))
              (cv.Pair (cv.Num 16) (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 14) (cv_snd cv_v)))
              (cv.Pair (cv.Num 13)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
              else
                cv.Pair (cv.Num 11)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_word_remove_remove_must_terminate (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_snd (cv_snd (cv_snd cv_v)))))
            else
              cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_remove_remove_must_terminate (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_remove_remove_must_terminate (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv.Pair (cv.Num 9)
                  (cv.Pair (cv_word_remove_remove_must_terminate (cv_fst (cv_snd cv_v)))
                    (cv_word_remove_remove_must_terminate (cv_snd (cv_snd cv_v))))
              else
                let cv0 :=
                  if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                    if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                            cv.Pair (cv.Num 1)
                              (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                  (cv.Pair
                                    (cv_word_remove_remove_must_terminate
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                          else cv.Num 0
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0;
                let cv1 :=
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                          cv.Pair (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv.Pair
                                (cv_word_remove_remove_must_terminate
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0;
                cv.Pair (cv.Num 8)
                  (cv.Pair cv0
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv1)))
            else cv_word_remove_remove_must_terminate (cv_snd cv_v)
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv.Num 2) (cv_snd cv_v)))
              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 18) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_op cv_w cv_rest.
    cv_word_inst_reduce_const cv_op cv_w cv_rest =
    cv_if (cv_eq cv_w (cv$Num 0))
      (cv_if
         (cv_if (cv_eq cv_op (cv$Num 0)) (cv$Num 1) (cv_if (cv_eq cv_op (cv$Num 3)) (cv$Num 1) (cv_eq cv_op (cv$Num 4))))
         (cv_if (cv_ispair cv_rest)
            (cv_if (cv_ispair (cv_snd cv_rest)) (cv$Pair (cv$Num 4) (cv$Pair cv_op cv_rest)) (cv_fst cv_rest))
            (cv$Pair (cv$Num 0) cv_w))
         (cv_if (cv_eq cv_op (cv$Num 2)) (cv$Pair (cv$Num 0) (cv$Num 0))
            (cv$Pair (cv$Num 4) (cv$Pair cv_op (cv$Pair (cv$Pair (cv$Num 0) cv_w) cv_rest)))))
      (cv$Pair (cv$Num 4) (cv$Pair cv_op (cv$Pair (cv$Pair (cv$Num 0) cv_w) cv_rest))) -/
def cv_word_inst_reduce_const (cv_op : cv) (cv_w : cv) (cv_rest : cv) : cv :=
  cv_if (cv_eq cv_w (cv.Num 0))
    (cv_if
      (cv_if (cv_eq cv_op (cv.Num 0)) (cv.Num 1) (cv_if (cv_eq cv_op (cv.Num 3)) (cv.Num 1) (cv_eq cv_op (cv.Num 4))))
      (cv_if (cv_ispair cv_rest)
        (cv_if (cv_ispair (cv_snd cv_rest)) (cv.Pair (cv.Num 4) (cv.Pair cv_op cv_rest)) (cv_fst cv_rest))
        (cv.Pair (cv.Num 0) cv_w))
      (cv_if (cv_eq cv_op (cv.Num 2)) (cv.Pair (cv.Num 0) (cv.Num 0))
        (cv.Pair (cv.Num 4) (cv.Pair cv_op (cv.Pair (cv.Pair (cv.Num 0) cv_w) cv_rest)))))
    (cv.Pair (cv.Num 4) (cv.Pair cv_op (cv.Pair (cv.Pair (cv.Num 0) cv_w) cv_rest)))

/- HOL4: ∀cv_v.
    cv_word_inst_convert_sub cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v)))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv_v)))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                       (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 5)
                                             (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                                   (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv$Num 0))))))
                           (cv$Num 0))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv$Num 0)))))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                       (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                                       (cv$Pair
                                          (cv$Pair (cv$Num 4)
                                             (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                          (cv$Num 0)))))) (cv$Num 0))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                           (cv$Num 0))))))
            (cv_if (cv_ispair (cv_snd cv_v))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 5)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                             (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))) (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair
                                    (cv$Pair (cv$Num 4)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                     (cv$Pair (cv$Num 4)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                              (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                                    (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v))) (cv$Num 0)))))) (cv$Num 0))))
               (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst cv_v))) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                       (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                                       (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v))) (cv$Num 0)))))) (cv$Num 0))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_v))) (cv$Num 0)))))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                       (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                                       (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v))) (cv$Num 0)))))) (cv$Num 0))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_v))) (cv$Num 0))))))
            (cv_if (cv_ispair (cv_fst cv_v))
               (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 5)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                                       (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair
                                       (cv$Pair (cv$Num 4)
                                          (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd (cv_snd cv_v)))))))
                        (cv$Pair (cv$Num 4)
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                 (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                           (cv$Pair (cv$Num 4)
                              (cv$Pair (cv$Num 1)
                                 (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                    (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                        (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v)))
                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv$Pair (cv$Num 0)
                                 (cv_int_add (cv_snd (cv_fst cv_v)) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))))
                           (cv$Num 0))))
                  (cv$Pair (cv$Num 4)
                     (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_v))) (cv$Num 0))))) (cv$Num 0))))
      (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv$Num 0))) -/
def cv_word_inst_convert_sub (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst cv_v)))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                          (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv.Pair (cv.Num 5)
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 5)
                              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                            (cv.Num 0))))))
                  (cv.Num 0))))
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 1)
                (cv.Pair
                  (cv.Pair (cv.Num 5)
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  (cv.Num 0)))))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                          (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair
                      (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv.Pair
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                            (cv.Num 0))))))
                  (cv.Num 0))))
            (cv.Pair (cv.Num 4)
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  (cv.Num 0))))))
        (cv_if (cv_ispair (cv_snd cv_v))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 5)
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                        (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                      (cv.Pair
                        (cv.Pair (cv.Num 4)
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                        (cv_snd (cv_snd cv_v)))))))
              (cv.Pair (cv.Num 4)
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                    (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                        (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v))) (cv.Num 0))))))
                (cv.Num 0))))
          (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst cv_v))) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                          (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v))) (cv.Num 0))))))
                  (cv.Num 0))))
            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_v))) (cv.Num 0)))))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                          (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v))) (cv.Num 0))))))
                  (cv.Num 0))))
            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_v))) (cv.Num 0))))))
        (cv_if (cv_ispair (cv_fst cv_v))
          (cv_if (cv_ispair (cv_snd cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 5)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))
                          (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                        (cv.Pair
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                          (cv_snd (cv_snd cv_v)))))))
                (cv.Pair (cv.Num 4)
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
                (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v))))))
                  (cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                        (cv.Pair (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v)))
                          (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                    (cv.Pair (cv.Num 0)
                      (cv_int_add (cv_snd (cv_fst cv_v)) (cv_int_neg (cv_snd (cv_fst (cv_snd cv_v)))))))
                  (cv.Num 0))))
            (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_v))) (cv.Num 0)))))
          (cv.Num 0))))
    (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_word_inst_op_consts cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv_int_neg (cv$Num 1))))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_word_inst_op_consts (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv_int_neg (cv.Num 1))))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_op cv_ls.
    cv_word_inst_optimize_consts cv_op cv_ls =
    (let
       cv0 = cv_PARTITION_is_const cv_ls
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (let
               cv1 = cv_snd (cv_word_simp_int_op cv_op (cv_MAP_rm_const (cv_fst cv0)))
             in
               cv_word_inst_reduce_const cv_op cv1 (cv_snd cv0)) (cv$Pair (cv$Num 4) (cv$Pair cv_op (cv_snd cv0))))
         (cv$Num 0)) -/
def cv_word_inst_optimize_consts (cv_op : cv) (cv_ls : cv) : cv :=
  let cv0 := cv_PARTITION_is_const cv_ls;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (let cv1 := cv_snd (cv_word_simp_int_op cv_op (cv_MAP_rm_const (cv_fst cv0)));
      cv_word_inst_reduce_const cv_op cv1 (cv_snd cv0))
      (cv.Pair (cv.Num 4) (cv.Pair cv_op (cv_snd cv0))))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_word_inst_pull_exp cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_word_inst_pull_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                   (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                            (let
                               cv0 =
                                 cv_backend_cv_pull_exp_list
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                               cv1 = cv_word_inst_pull_ops (cv$Num 4) cv0 (cv$Num 0)
                             in
                               cv_word_inst_optimize_consts (cv$Num 4) cv1)
                            (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 4)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                            (let
                               cv0 =
                                 cv_backend_cv_pull_exp_list
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                               cv1 = cv_word_inst_pull_ops (cv$Num 3) cv0 (cv$Num 0)
                             in
                               cv_word_inst_optimize_consts (cv$Num 3) cv1)
                            (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 3))))
                   (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (let
                            cv0 =
                              cv_backend_cv_pull_exp_list
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                            cv1 = cv_word_inst_pull_ops (cv$Num 2) cv0 (cv$Num 0)
                          in
                            cv_word_inst_optimize_consts (cv$Num 2) cv1)
                         (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 2))))
                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                   (let cv0 = cv_backend_cv_pull_exp_list (cv_snd (cv_snd cv_v)) in cv_word_inst_convert_sub cv0)
                   (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (let
                            cv0 =
                              cv_backend_cv_pull_exp_list
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                            cv1 = cv_word_inst_pull_ops (cv$Num 0) cv0 (cv$Num 0)
                          in
                            cv_word_inst_optimize_consts (cv$Num 0) cv1)
                         (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 0))))))
          (cv$Pair (cv$Num 3) (cv_word_inst_pull_exp (cv_snd cv_v))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v)))
          (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_backend_cv_pull_exp_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_word_inst_pull_exp (cv_fst cv_v)) (cv_backend_cv_pull_exp_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_word_inst_pull_exp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_inst_pull_exp (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) then
            if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                    let cv0 :=
                      cv_backend_cv_pull_exp_list
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                    let cv1 := cv_word_inst_pull_ops (cv.Num 4) cv0 (cv.Num 0);
                    cv_word_inst_optimize_consts (cv.Num 4) cv1
                  else cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v)))
                else cv_word_inst_op_consts (cv.Num 4)
              else
                if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                    let cv0 :=
                      cv_backend_cv_pull_exp_list
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                    let cv1 := cv_word_inst_pull_ops (cv.Num 3) cv0 (cv.Num 0);
                    cv_word_inst_optimize_consts (cv.Num 3) cv1
                  else cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v)))
                else cv_word_inst_op_consts (cv.Num 3)
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  let cv0 :=
                    cv_backend_cv_pull_exp_list
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                  let cv1 := cv_word_inst_pull_ops (cv.Num 2) cv0 (cv.Num 0);
                  cv_word_inst_optimize_consts (cv.Num 2) cv1
                else cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v)))
              else cv_word_inst_op_consts (cv.Num 2)
          else
            if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) then
              let cv0 := cv_backend_cv_pull_exp_list (cv_snd (cv_snd cv_v));
              cv_word_inst_convert_sub cv0
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  let cv0 :=
                    cv_backend_cv_pull_exp_list
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                  let cv1 := cv_word_inst_pull_ops (cv.Num 0) cv0 (cv.Num 0);
                  cv_word_inst_optimize_consts (cv.Num 0) cv1
                else cv_word_inst_pull_exp (cv_fst (cv_snd (cv_snd cv_v)))
              else cv_word_inst_op_consts (cv.Num 0)
      else cv.Pair (cv.Num 3) (cv_word_inst_pull_exp (cv_snd cv_v))
    else
      cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_backend_cv_pull_exp_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_word_inst_pull_exp (cv_fst cv_v)) (cv_backend_cv_pull_exp_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_word_inst_flatten_exp cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_fst (cv_snd cv_v))
                   (cv$Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_word_inst_flatten_exp (cv_snd (cv_snd (cv_snd cv_v)))))))
             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                   (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv$Num 4)
                               (cv$Pair (cv$Num 4)
                                  (cv$Pair
                                     (cv_word_inst_flatten_exp
                                        (cv$Pair (cv$Num 4)
                                           (cv$Pair (cv$Num 4)
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                     (cv$Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                            (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))))
                         (cv_word_inst_op_consts (cv$Num 4)))
                      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv$Pair (cv$Num 4)
                               (cv$Pair (cv$Num 3)
                                  (cv$Pair
                                     (cv_word_inst_flatten_exp
                                        (cv$Pair (cv$Num 4)
                                           (cv$Pair (cv$Num 3)
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                     (cv$Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                            (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))))
                         (cv_word_inst_op_consts (cv$Num 3))))
                   (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv$Num 4)
                            (cv$Pair (cv$Num 2)
                               (cv$Pair
                                  (cv_word_inst_flatten_exp
                                     (cv$Pair (cv$Num 4)
                                        (cv$Pair (cv$Num 2)
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv$Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                         (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 2))))
                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 1) (cv_backend_cv_flatten_exp_list (cv_snd (cv_snd cv_v)))))
                   (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv$Num 4)
                            (cv$Pair (cv$Num 0)
                               (cv$Pair
                                  (cv_word_inst_flatten_exp
                                     (cv$Pair (cv$Num 4)
                                        (cv$Pair (cv$Num 0)
                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv$Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                         (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v))))) (cv_word_inst_op_consts (cv$Num 0))))))
          (cv$Pair (cv$Num 3) (cv_word_inst_flatten_exp (cv_snd cv_v))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 2) (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v)))
          (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_backend_cv_flatten_exp_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv_word_inst_flatten_exp (cv_fst cv_v)) (cv_backend_cv_flatten_exp_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_word_inst_flatten_exp : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          cv.Pair (cv.Num 5)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_inst_flatten_exp (cv_snd (cv_snd (cv_snd cv_v))))))
        else
          if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v))) then
            if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) then
              if h : c2b (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                    cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair
                          (cv_word_inst_flatten_exp
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                          (cv.Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                  else cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))
                else cv_word_inst_op_consts (cv.Num 4)
              else
                if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                    cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair
                          (cv_word_inst_flatten_exp
                            (cv.Pair (cv.Num 4)
                              (cv.Pair (cv.Num 3)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                          (cv.Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                  else cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))
                else cv_word_inst_op_consts (cv.Num 3)
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair
                        (cv_word_inst_flatten_exp
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv.Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                else cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))
              else cv_word_inst_op_consts (cv.Num 2)
          else
            if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) then
              cv.Pair (cv.Num 4) (cv.Pair (cv.Num 1) (cv_backend_cv_flatten_exp_list (cv_snd (cv_snd cv_v))))
            else
              if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  cv.Pair (cv.Num 4)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv_word_inst_flatten_exp
                          (cv.Pair (cv.Num 4)
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv.Pair (cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                else cv_word_inst_flatten_exp (cv_fst (cv_snd (cv_snd cv_v)))
              else cv_word_inst_op_consts (cv.Num 0)
      else cv.Pair (cv.Num 3) (cv_word_inst_flatten_exp (cv_snd cv_v))
    else
      cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 2) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_backend_cv_flatten_exp_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_word_inst_flatten_exp (cv_fst cv_v)) (cv_backend_cv_flatten_exp_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

end backend_word_cv
