import CakeML.CvTranslator.Generated.BackendCv1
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


/- HOL4: ∀x_xs. list_enc_prod_enc_mlstring_enc x_xs = list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x_xs -/
def list_enc_prod_enc_mlstring_enc (x_xs : List (mlstring × Nat × Nat)) : app_list Nat :=
  list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc)) x_xs

/- HOL4: ∀x_xs.
    list_enc_prod_enc_mlstring_enc_3 x_xs =
    list_enc
      (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))))
      x_xs -/
def list_enc_prod_enc_mlstring_enc_3 (x_xs : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) : app_list Nat :=
  list_enc
    (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))))
    x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_mlstring_enc_2 x_xs = list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) x_xs -/
def list_enc_prod_enc_mlstring_enc_2 (x_xs : List (mlstring × var_name)) : app_list Nat :=
  list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) x_xs

/- HOL4: ∀x_xs.
    list_enc_option_enc_o_sum_enc_ x_xs =
    list_enc
      (option_enc
         (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
          (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_xs -/
def list_enc_option_enc_o_sum_enc_ (x_xs : List (Option (spt Nat))) : app_list Nat :=
  list_enc
    (option_enc
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
        if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
    x_xs

/- HOL4: ∀x_xs. list_enc_mlstring_enc_recordty x_xs = list_enc mlstring_enc x_xs -/
def list_enc_mlstring_enc_recordty (x_xs : List mlstring) : app_list Nat := list_enc mlstring_enc x_xs

/- HOL4: ∀x_xs. list_enc_lab_to_target_shmem_i x_xs = list_enc lab_to_target_shmem_info_num_enc x_xs -/
def list_enc_lab_to_target_shmem_i (x_xs : List shmem_info_num) : app_list Nat :=
  list_enc lab_to_target_shmem_info_num_enc x_xs

/- HOL4: ∀x_xs. list_enc_ffi_ffiname_enc x_xs = list_enc ffi_ffiname_enc x_xs -/
def list_enc_ffi_ffiname_enc (x_xs : List ffiname) : app_list Nat := list_enc ffi_ffiname_enc x_xs

/- HOL4: ∀x_xs. list_enc_char_enc x_xs = list_enc char_enc x_xs -/
def list_enc_char_enc (x_xs : List char) : app_list Nat := list_enc char_enc x_xs

/- HOL4: ∀x_xs. list_enc'_num_enc' x_xs = list_enc' num_enc' x_xs -/
def list_enc'_num_enc' (x_xs : List Nat) : num_tree := list_enc' num_enc' x_xs

/- HOL4: ∀x_xs. list_enc'_closLang_const_part_ x_xs = list_enc' closLang_const_part_enc' x_xs -/
def list_enc'_closLang_const_part_ (x_xs : List const_part) : num_tree :=
  list_enc' closLang_const_part_enc' x_xs

/- HOL4: ∀x_xs. list_enc'_chr_enc' x_xs = list_enc' chr_enc' x_xs -/
def list_enc'_chr_enc' (x_xs : List char) : num_tree := list_enc' chr_enc' x_xs

/- HOL4: ∀cv_code. cv_lab_to_target_get_zero_labs_acc cv_code = cv_FOLDR_sec_get_zero_labs_acc_LN cv_code (cv$Num 0) -/
def cv_lab_to_target_get_zero_labs_acc (cv_code : cv) : cv :=
  cv_FOLDR_sec_get_zero_labs_acc_LN cv_code (cv.Num 0)

/- HOL4: ∀cv_labs cv_code.
    cv_lab_to_target_zero_labs_acc_exist cv_labs cv_code =
    (let cv0 = cv_toAList (cv_lab_to_target_get_zero_labs_acc cv_code) in cv_EVERY_lam_pair_CASE_lam_lam_LE cv0 cv_labs) -/
def cv_lab_to_target_zero_labs_acc_exist (cv_labs : cv) (cv_code : cv) : cv :=
  let cv0 := cv_toAList (cv_lab_to_target_get_zero_labs_acc cv_code);
  cv_EVERY_lam_pair_CASE_lam_lam_LE cv0 cv_labs

/- HOL4: ∀cv_pos cv_v cv_acc.
    cv_lab_to_target_lines_upd_lab_len cv_pos cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
            (cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
               (cv_snd cv_v)
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))) cv_acc))
            (cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  cv_acc)))
         (cv_if (cv_ispair (cv_fst cv_v))
            (let
               cv0 = cv_if (cv_sub (cv$Num 1) (cv_mod cv_pos (cv$Num 2))) (cv$Num 0) (cv$Num 1)
             in
               cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos cv0) (cv_snd cv_v)
                 (cv$Pair
                    (cv$Pair (cv$Num 0)
                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) cv0)))
                    cv_acc)) (cv$Num 0))) (cv$Pair (cv_REVERSE cv_acc) cv_pos) -/
def cv_lab_to_target_lines_upd_lab_len (cv_pos : cv) (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
        (cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
          (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))
            cv_acc))
        (cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
            cv_acc)))
      (cv_if (cv_ispair (cv_fst cv_v))
        (let cv0 := cv_if (cv_sub (cv.Num 1) (cv_mod cv_pos (cv.Num 2))) (cv.Num 0) (cv.Num 1);
        cv_lab_to_target_lines_upd_lab_len (cv_add cv_pos cv0) (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) cv0)))
            cv_acc))
        (cv.Num 0)))
    (cv.Pair (cv_REVERSE cv_acc) cv_pos)

/- HOL4: ∀cv_v cv_pos.
    cv_lab_to_target_upd_lab_len cv_pos cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_lab_to_target_lines_upd_lab_len cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 0)
          in
            cv_if (cv_ispair cv0)
              (let
                 cv1 = cv_lab_to_target_upd_lab_len (cv_snd cv0) (cv_snd cv_v)
               in
                 cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd (cv_fst cv_v))))) cv1)
              (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_lab_to_target_upd_lab_len (cv_pos : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (let cv0 := cv_lab_to_target_lines_upd_lab_len cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 0);
      cv_if (cv_ispair cv0)
        (let cv1 := cv_lab_to_target_upd_lab_len (cv_snd cv0) (cv_snd cv_v);
        cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd (cv_fst cv_v))))) cv1)
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_pos cv_v cv_labs.
    cv_lab_to_target_section_labels cv_pos cv_v cv_labs =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
            (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
               (cv_snd cv_v) cv_labs)
            (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
               cv_labs))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))))
               (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
                  (cv$Pair
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                        (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))) cv_labs))
               (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
                  cv_labs)) (cv$Num 0))) (cv$Pair cv_pos cv_labs) -/
def cv_lab_to_target_section_labels (cv_pos : cv) (cv_v : cv) (cv_labs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
        (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))) (cv_snd cv_v)
          cv_labs)
        (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
          cv_labs))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))))
          (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
            (cv.Pair
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
              cv_labs))
          (cv_lab_to_target_section_labels (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v)
            cv_labs))
        (cv.Num 0)))
    (cv.Pair cv_pos cv_labs)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.shmem_extra cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.shmem_extra (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.sec_pos_len cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.sec_pos_len (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.pos cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.pos (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v. cv_lab_to_target_recordtype.config.seldef.labels cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.labels (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.init_clock cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.init_clock (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.hash_size cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.hash_size (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.config.seldef.ffi_names cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.config.seldef.ffi_names (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_line_bytes cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v))))
      (cv$Num 0) -/
def cv_lab_to_target_line_bytes (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_prog_to_bytes cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_APPEND (cv_lab_to_target_line_bytes (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))
               (cv_lab_to_target_prog_to_bytes
                  (cv$Pair
                     (cv$Pair (cv_fst (cv_fst cv_v))
                        (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                     (cv_snd cv_v)))) (cv_lab_to_target_prog_to_bytes (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_lab_to_target_prog_to_bytes (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
        (cv_APPEND (cv_lab_to_target_line_bytes (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))
          (cv_lab_to_target_prog_to_bytes
            (cv.Pair
              (cv.Pair (cv_fst (cv_fst cv_v))
                (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
              (cv_snd cv_v))))
        (cv_lab_to_target_prog_to_bytes (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_nop.
    cv_lab_to_target_add_nop cv_nop cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
            (cv$Pair
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                        (cv$Pair (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) cv_nop)
                           (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv$Num 1)))))) (cv_snd cv_v))
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                     (cv$Pair (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) cv_nop)
                        (cv_add (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))) (cv$Num 1))))) (cv_snd cv_v)))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv$Pair
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
               (cv_lab_to_target_add_nop cv_nop (cv_snd cv_v))) (cv$Num 0))) (cv$Num 0) -/
def cv_lab_to_target_add_nop (cv_nop : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
        (cv.Pair
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                (cv.Pair (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) cv_nop)
                  (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv.Num 1))))))
          (cv_snd cv_v))
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
              (cv.Pair (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) cv_nop)
                (cv_add (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Num 1)))))
          (cv_snd cv_v)))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
          (cv_lab_to_target_add_nop cv_nop (cv_snd cv_v)))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_bytes cv_len cv_nop.
    cv_lab_to_target_pad_bytes cv_bytes cv_len cv_nop =
    (let
       cv0 = cv_LENGTH cv_bytes
     in
       cv_if (cv_sub (cv$Num 1) (cv_lt cv0 cv_len)) cv_bytes
         (cv_TAKE cv_len (cv_APPEND cv_bytes (cv_FLAT (cv_REPLICATE cv_len cv_nop))))) -/
def cv_lab_to_target_pad_bytes (cv_bytes : cv) (cv_len : cv) (cv_nop : cv) : cv :=
  let cv0 := cv_LENGTH cv_bytes;
  cv_if (cv_sub (cv.Num 1) (cv_lt cv0 cv_len)) cv_bytes
    (cv_TAKE cv_len (cv_APPEND cv_bytes (cv_FLAT (cv_REPLICATE cv_len cv_nop))))

/- HOL4: ∀cv_nop cv_v cv_aux.
    cv_lab_to_target_pad_section cv_nop cv_v cv_aux =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v)))
            (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
               (cv$Pair
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                           (cv$Pair
                              (cv_lab_to_target_pad_bytes (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) cv_nop)
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))) cv_aux))
            (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
               (cv$Pair
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv$Pair
                           (cv_lab_to_target_pad_bytes (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))) cv_nop) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                  cv_aux)))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
               (cv$Pair
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                     (cv_lab_to_target_add_nop cv_nop cv_aux) cv_aux))) (cv$Num 0))) (cv_REVERSE cv_aux) -/
def cv_lab_to_target_pad_section (cv_nop : cv) (cv_v : cv) (cv_aux : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v)))
        (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                  (cv.Pair
                    (cv_lab_to_target_pad_bytes (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) cv_nop)
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))
            cv_aux))
        (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v)))
                (cv.Pair
                  (cv_lab_to_target_pad_bytes (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                    (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))) cv_nop)
                  (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
            cv_aux)))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv_lab_to_target_pad_section cv_nop (cv_snd cv_v)
          (cv.Pair
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))) (cv_lab_to_target_add_nop cv_nop cv_aux)
              cv_aux)))
        (cv.Num 0)))
    (cv_REVERSE cv_aux)

/- HOL4: ∀cv_v cv_nop.
    cv_lab_to_target_pad_code cv_nop cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv_fst (cv_fst cv_v))
               (cv$Pair (cv_lab_to_target_pad_section cv_nop (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 0))
                  (cv_snd (cv_snd (cv_fst cv_v))))) (cv_lab_to_target_pad_code cv_nop (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_lab_to_target_pad_code (cv_nop : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair
        (cv.Pair (cv_fst (cv_fst cv_v))
          (cv.Pair (cv_lab_to_target_pad_section cv_nop (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 0))
            (cv_snd (cv_snd (cv_fst cv_v)))))
        (cv_lab_to_target_pad_code cv_nop (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_e.
    cv_lab_to_target_list_add_if_fresh cv_e cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_eq cv_e (cv_fst cv_v)) (cv$Pair (cv_fst cv_v) (cv_snd cv_v))
         (cv$Pair (cv_fst cv_v) (cv_lab_to_target_list_add_if_fresh cv_e (cv_snd cv_v)))) (cv$Pair cv_e (cv$Num 0)) -/
def cv_lab_to_target_list_add_if_fresh (cv_e : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_eq cv_e (cv_fst cv_v)) (cv.Pair (cv_fst cv_v) (cv_snd cv_v))
      (cv.Pair (cv_fst cv_v) (cv_lab_to_target_list_add_if_fresh cv_e (cv_snd cv_v))))
    (cv.Pair cv_e (cv.Num 0))

/- HOL4: ∀cv_w cv_v.
    cv_lab_to_target_lab_inst cv_w cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 1) cv_w)
               (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) cv_w))) (cv$Pair (cv$Num 3) cv_w))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_w))))
            (cv$Pair (cv$Num 1) cv_w))) (cv$Pair (cv$Num 1) cv_w) -/
def cv_lab_to_target_lab_inst (cv_w : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 1) cv_w)
          (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) cv_w)))
        (cv.Pair (cv.Num 3) cv_w))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_w))))
        (cv.Pair (cv.Num 1) cv_w)))
    (cv.Pair (cv.Num 1) cv_w)

/- HOL4: ∀cv_v.
    cv_lab_to_target_get_memop_info cv_v =
    cv_if (cv_lt (cv$Num 3) cv_v)
      (cv_if (cv_lt (cv$Num 5) cv_v)
         (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Pair (cv$Num 1) (cv$Num 4)) (cv$Pair (cv$Num 1) (cv$Num 2)))
         (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Pair (cv$Num 1) (cv$Num 1)) (cv$Pair (cv$Num 1) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 1) cv_v)
         (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 0) (cv$Num 4)) (cv$Pair (cv$Num 0) (cv$Num 2)))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 0) (cv$Num 1)) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_lab_to_target_get_memop_info (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_v)
    (cv_if (cv_lt (cv.Num 5) cv_v)
      (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Pair (cv.Num 1) (cv.Num 4)) (cv.Pair (cv.Num 1) (cv.Num 2)))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Pair (cv.Num 1) (cv.Num 1)) (cv.Pair (cv.Num 1) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 0) (cv.Num 4)) (cv.Pair (cv.Num 0) (cv.Num 2)))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 0) (cv.Num 1)) (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v cv_pos cv_ffi_names cv_shmem_info.
    cv_lab_to_target_get_shmem_info cv_v cv_pos cv_ffi_names cv_shmem_info =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))
                  (cv_lab_to_target_get_shmem_info
                     (cv$Pair
                        (cv$Pair (cv_fst (cv_fst cv_v))
                           (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv_snd cv_v))
                     (cv_add cv_pos
                        (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                     cv_ffi_names cv_shmem_info)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                     (let
                        cv0 =
                          cv_lab_to_target_get_memop_info
                            (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                      in
                        cv_if (cv_ispair cv0)
                          (cv_lab_to_target_get_shmem_info
                             (cv$Pair
                                (cv$Pair (cv_fst (cv_fst cv_v))
                                   (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                (cv_snd cv_v))
                             (cv_add cv_pos
                                (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                             (cv_APPEND cv_ffi_names (cv$Pair (cv$Pair (cv$Num 1) (cv_fst cv0)) (cv$Num 0)))
                             (cv_APPEND cv_shmem_info
                                (cv$Pair
                                   (cv$Pair cv_pos
                                      (cv$Pair (cv_snd cv0)
                                         (cv$Pair
                                            (cv_if
                                               (cv_ispair
                                                  (cv_snd
                                                     (cv_snd
                                                        (cv_snd
                                                           (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                               (cv_fst
                                                  (cv_snd
                                                     (cv_snd
                                                        (cv_snd
                                                           (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                               (cv$Num 0))
                                            (cv$Pair
                                               (cv_if
                                                  (cv_ispair
                                                     (cv_snd
                                                        (cv_snd
                                                           (cv_snd
                                                              (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                                  (cv_snd
                                                     (cv_snd
                                                        (cv_snd
                                                           (cv_snd
                                                              (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                                  (cv$Num 0))
                                               (cv$Pair
                                                  (cv_fst
                                                     (cv_snd
                                                        (cv_snd
                                                           (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                                                  (cv_add cv_pos
                                                     (cv_LENGTH
                                                        (cv_fst
                                                           (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))))))
                                   (cv$Num 0)))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))
                        (cv_lab_to_target_get_shmem_info
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_fst cv_v))
                                 (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                              (cv_snd cv_v))
                           (cv_add cv_pos
                              (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                           cv_ffi_names cv_shmem_info) (cv$Num 0))))
               (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))
                  (cv_lab_to_target_get_shmem_info
                     (cv$Pair
                        (cv$Pair (cv_fst (cv_fst cv_v))
                           (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv_snd cv_v)) cv_pos cv_ffi_names cv_shmem_info) (cv$Num 0)))
            (cv_lab_to_target_get_shmem_info (cv_snd cv_v) cv_pos cv_ffi_names cv_shmem_info)) (cv$Num 0))
      (cv$Pair cv_ffi_names cv_shmem_info) -/
def cv_lab_to_target_get_shmem_info : cv → cv → cv → cv → cv
  | cv_v, cv_pos, cv_ffi_names, cv_shmem_info =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_fst (cv_snd (cv_fst cv_v)))) then
          if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))) then
            if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))) then
              cv_lab_to_target_get_shmem_info
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv_v))
                    (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  (cv_snd cv_v))
                (cv_add cv_pos (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                cv_ffi_names cv_shmem_info
            else
              if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))) then
                let cv0 :=
                  cv_lab_to_target_get_memop_info
                    (cv_fst (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))));
                if h : c2b (cv_ispair cv0) then
                  cv_lab_to_target_get_shmem_info
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv_v))
                        (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      (cv_snd cv_v))
                    (cv_add cv_pos (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                    (cv_APPEND cv_ffi_names (cv.Pair (cv.Pair (cv.Num 1) (cv_fst cv0)) (cv.Num 0)))
                    (cv_APPEND cv_shmem_info
                      (cv.Pair
                        (cv.Pair cv_pos
                          (cv.Pair (cv_snd cv0)
                            (cv.Pair
                              (cv_if
                                (cv_ispair
                                  (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                (cv_fst
                                  (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                (cv.Num 0))
                              (cv.Pair
                                (cv_if
                                  (cv_ispair
                                    (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                  (cv_snd
                                    (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))
                                  (cv.Num 0))
                                (cv.Pair
                                  (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                                  (cv_add cv_pos
                                    (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))))))))
                        (cv.Num 0)))
                else cv.Num 0
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))) then
                  cv_lab_to_target_get_shmem_info
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv_v))
                        (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      (cv_snd cv_v))
                    (cv_add cv_pos (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))))
                    cv_ffi_names cv_shmem_info
                else cv.Num 0
          else
            if h : c2b (cv_ispair (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))) then
              cv_lab_to_target_get_shmem_info
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv_v))
                    (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  (cv_snd cv_v))
                cv_pos cv_ffi_names cv_shmem_info
            else cv.Num 0
        else cv_lab_to_target_get_shmem_info (cv_snd cv_v) cv_pos cv_ffi_names cv_shmem_info
      else cv.Num 0
    else cv.Pair cv_ffi_names cv_shmem_info
  termination_by v _ _ _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_v.
    cv_lab_to_target_get_label cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv$Num 0)) (cv_snd (cv_snd cv_v)))
            (cv_snd cv_v))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv_v)))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_lab_to_target_get_label (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv.Num 0)) (cv_snd (cv_snd cv_v))) (cv_snd cv_v))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv_v)))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v cv_labs.
    cv_lab_to_target_find_pos cv_v cv_labs =
    cv_if (cv_ispair cv_v)
      (cv_misc_lookup_any (cv_snd cv_v) (cv_misc_lookup_any (cv_fst cv_v) cv_labs (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_lab_to_target_find_pos (cv_v : cv) (cv_labs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_misc_lookup_any (cv_snd cv_v) (cv_misc_lookup_any (cv_fst cv_v) cv_labs (cv.Num 0)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv_ffis cv_s.
    cv_lab_to_target_get_ffi_index cv_ffis cv_s = cv_misc_the (cv$Num 0) (cv_misc_find_index cv_s cv_ffis (cv$Num 0)) -/
def cv_lab_to_target_get_ffi_index (cv_ffis : cv) (cv_s : cv) : cv :=
  cv_misc_the (cv.Num 0) (cv_misc_find_index cv_s cv_ffis (cv.Num 0))

/- HOL4: ∀cv_v cv_ffis cv_labs cv_pos.
    cv_lab_to_target_get_jump_offset cv_v cv_ffis cv_labs cv_pos =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_int_neg
                  (cv_add cv_pos
                     (cv_mul
                        (cv_add (cv$Num 3) (cv_lab_to_target_get_ffi_index cv_ffis (cv$Pair (cv$Num 0) (cv_snd cv_v))))
                        (cv$Num 16))))
               (cv_int_add
                  (cv_lab_to_target_find_pos
                     (cv_lab_to_target_get_label
                        (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))) cv_labs)
                  (cv_int_neg cv_pos)))
            (cv_int_add
               (cv_lab_to_target_find_pos (cv_lab_to_target_get_label (cv$Pair (cv$Num 2) (cv_snd cv_v))) cv_labs)
               (cv_int_neg cv_pos)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_int_add
               (cv_lab_to_target_find_pos
                  (cv_lab_to_target_get_label
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_labs) (cv_int_neg cv_pos))
            (cv_int_add
               (cv_lab_to_target_find_pos (cv_lab_to_target_get_label (cv$Pair (cv$Num 0) (cv_snd cv_v))) cv_labs)
               (cv_int_neg cv_pos))))
      (cv_if (cv_lt (cv$Num 5) cv_v) (cv_int_neg (cv_add cv_pos (cv$Num 16))) (cv_int_neg (cv_add cv_pos (cv$Num 32)))) -/
def cv_lab_to_target_get_jump_offset (cv_v : cv) (cv_ffis : cv) (cv_labs : cv) (cv_pos : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_int_neg
            (cv_add cv_pos
              (cv_mul (cv_add (cv.Num 3) (cv_lab_to_target_get_ffi_index cv_ffis (cv.Pair (cv.Num 0) (cv_snd cv_v))))
                (cv.Num 16))))
          (cv_int_add
            (cv_lab_to_target_find_pos
              (cv_lab_to_target_get_label (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              cv_labs)
            (cv_int_neg cv_pos)))
        (cv_int_add (cv_lab_to_target_find_pos (cv_lab_to_target_get_label (cv.Pair (cv.Num 2) (cv_snd cv_v))) cv_labs)
          (cv_int_neg cv_pos)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_int_add
          (cv_lab_to_target_find_pos
            (cv_lab_to_target_get_label
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            cv_labs)
          (cv_int_neg cv_pos))
        (cv_int_add (cv_lab_to_target_find_pos (cv_lab_to_target_get_label (cv.Pair (cv.Num 0) (cv_snd cv_v))) cv_labs)
          (cv_int_neg cv_pos))))
    (cv_if (cv_lt (cv.Num 5) cv_v) (cv_int_neg (cv_add cv_pos (cv.Num 16))) (cv_int_neg (cv_add cv_pos (cv.Num 32))))

/- HOL4: ∀cv_v.
    cv_lab_to_target_find_ffi_names cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                              (cv_lab_to_target_list_add_if_fresh
                                 (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                                 (cv_lab_to_target_find_ffi_names
                                    (cv$Pair
                                       (cv$Pair (cv_fst (cv_fst cv_v))
                                          (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v))))
                                             (cv_snd (cv_snd (cv_fst cv_v))))) (cv_snd cv_v))))
                              (cv_lab_to_target_find_ffi_names
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst cv_v))
                                       (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                    (cv_snd cv_v))))
                           (cv_lab_to_target_find_ffi_names
                              (cv$Pair
                                 (cv$Pair (cv_fst (cv_fst cv_v))
                                    (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                                 (cv_snd cv_v))))
                        (cv_lab_to_target_find_ffi_names
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_fst cv_v))
                                 (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                              (cv_snd cv_v))))
                     (cv_lab_to_target_find_ffi_names
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_fst cv_v))
                              (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                           (cv_snd cv_v))))
                  (cv_lab_to_target_find_ffi_names
                     (cv$Pair
                        (cv$Pair (cv_fst (cv_fst cv_v))
                           (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv_snd cv_v))))
               (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))
                  (cv_lab_to_target_find_ffi_names
                     (cv$Pair
                        (cv$Pair (cv_fst (cv_fst cv_v))
                           (cv$Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv_snd cv_v))) (cv$Num 0))) (cv_lab_to_target_find_ffi_names (cv_snd cv_v))) (cv$Num 0))
      (cv$Num 0) -/
def cv_lab_to_target_find_ffi_names : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_fst (cv_snd (cv_fst cv_v)))) then
          if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))) then
            if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))) then
              if h : c2b (cv_ispair (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))) then
                if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))) then
                  if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))) then
                    if h : c2b (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v)))))))) then
                      cv_lab_to_target_list_add_if_fresh
                        (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))))))
                        (cv_lab_to_target_find_ffi_names
                          (cv.Pair
                            (cv.Pair (cv_fst (cv_fst cv_v))
                              (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                            (cv_snd cv_v)))
                    else
                      cv_lab_to_target_find_ffi_names
                        (cv.Pair
                          (cv.Pair (cv_fst (cv_fst cv_v))
                            (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                          (cv_snd cv_v))
                  else
                    cv_lab_to_target_find_ffi_names
                      (cv.Pair
                        (cv.Pair (cv_fst (cv_fst cv_v))
                          (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                        (cv_snd cv_v))
                else
                  cv_lab_to_target_find_ffi_names
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv_v))
                        (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                      (cv_snd cv_v))
              else
                cv_lab_to_target_find_ffi_names
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_fst cv_v))
                      (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                    (cv_snd cv_v))
            else
              cv_lab_to_target_find_ffi_names
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv_v))
                    (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  (cv_snd cv_v))
          else
            if h : c2b (cv_ispair (cv_fst (cv_fst (cv_snd (cv_fst cv_v))))) then
              cv_lab_to_target_find_ffi_names
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv_v))
                    (cv.Pair (cv_snd (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
                  (cv_snd cv_v))
            else cv.Num 0
        else cv_lab_to_target_find_ffi_names (cv_snd cv_v)
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_pos cv_v cv_labs.
    cv_lab_to_target_compute_labels_alt cv_pos cv_v cv_labs =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_lab_to_target_section_labels cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 0)
          in
            cv_if (cv_ispair cv0)
              (cv_lab_to_target_compute_labels_alt (cv_fst cv0) (cv_snd cv_v)
                 (cv_insert (cv_fst (cv_fst cv_v))
                    (cv_sptree_fromAList (cv$Pair (cv$Pair (cv$Num 0) cv_pos) (cv_snd cv0))) cv_labs)) (cv$Num 0))
         (cv$Num 0)) cv_labs -/
def cv_lab_to_target_compute_labels_alt (cv_pos : cv) (cv_v : cv) (cv_labs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (let cv0 := cv_lab_to_target_section_labels cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 0);
      cv_if (cv_ispair cv0)
        (cv_lab_to_target_compute_labels_alt (cv_fst cv0) (cv_snd cv_v)
          (cv_insert (cv_fst (cv_fst cv_v)) (cv_sptree_fromAList (cv.Pair (cv.Pair (cv.Num 0) cv_pos) (cv_snd cv0)))
            cv_labs))
        (cv.Num 0))
      (cv.Num 0))
    cv_labs

/- HOL4: ∀cv_v.
    cv_lab_filter_filter_skip cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv_fst (cv_fst cv_v))
               (cv$Pair (cv_FILTER_not_skip (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
            (cv_lab_filter_filter_skip (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
def cv_lab_filter_filter_skip (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair
        (cv.Pair (cv_fst (cv_fst cv_v))
          (cv.Pair (cv_FILTER_not_skip (cv_fst (cv_snd (cv_fst cv_v)))) (cv_snd (cv_snd (cv_fst cv_v)))))
        (cv_lab_filter_filter_skip (cv_snd cv_v)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀x_v y_name x_i. INDEX_FIND_0_lam___store_list x_v y_name x_i = INDEX_FIND x_i (λv0. v0 = y_name) x_v -/
def INDEX_FIND_0_lam___store_list (x_v : List store_name) (y_name : store_name) (x_i : Nat) : Option (Nat × store_name) :=
  INDEX_FIND x_i (fun v0 => v0 = y_name) x_v

/- HOL4: ∀x_v x_i. genlist_0_lam___2 x_v x_i = genlist x_i (λv0. 2 * v0) x_v -/
def genlist_0_lam___2 (x_v : Nat) (x_i : Nat) : List Nat := genlist x_i (fun v0 => 2 * v0) x_v

/- HOL4: ∀x_v x_e. FOLDR_sec_get_zero_labs_acc_LN x_v x_e = FOLDR sec_get_zero_labs_acc x_e x_v -/
def FOLDR_sec_get_zero_labs_acc_LN (x_v : List sec) (x_e : spt Unit) : spt Unit :=
  FOLDR sec_get_zero_labs_acc x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_line_get_zero_labs_acc x_v x_e = FOLDR line_get_zero_labs_acc x_e x_v -/
def FOLDR_line_get_zero_labs_acc (x_v : List line) (x_e : spt Unit) : spt Unit :=
  FOLDR line_get_zero_labs_acc x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_Append_prod_enc_ x_v x_e = FOLDR (λv0 v1. Append (prod_enc num_enc num_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc_ (x_v : List (Nat × Nat)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc num_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__9 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__9 (x_v : List (Nat × Nat × closLang.exp)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc closLang_exp_enc) v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__8 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__8 (x_v : List (Nat × Nat × bvl.exp)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc bvl_exp_enc) v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__7 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__7 (x_v : List (Nat × Nat × bvi.exp)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc (prod_enc num_enc bvi_exp_enc) v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__6 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc num_enc source_to_flat_environment_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__6 (x_v : List (Nat × environment)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc source_to_flat_environment_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__5 x_v x_e =
    FOLDR
      (λv0 v1.
         Append
           (prod_enc num_enc
              (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
                 (spt_enc'' source_to_flat_environment_enc) ∘ (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1)
      x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__5 (x_v : List (Nat × spt environment)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR
    (fun v0 v1 =>
      app_list.Append
        (prod_enc num_enc
          (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
              (spt_enc'' source_to_flat_environment_enc) ∘
            fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
          v0)
        v1)
    x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__4 x_v x_e =
    FOLDR
      (λv0 v1.
         Append
           (prod_enc mlstring_enc
              (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__4 (x_v : List (mlstring × Nat × Option (Nat × List (Nat × Nat)))) (x_e : app_list Nat) : app_list Nat :=
  FOLDR
    (fun v0 v1 =>
      app_list.Append
        (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))))
          v0)
        v1)
    x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__3 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc mlstring_enc source_to_flat_var_name_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__3 (x_v : List (mlstring × var_name)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc mlstring_enc source_to_flat_var_name_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__2 x_v x_e =
    FOLDR
      (λv0 v1.
         Append
           (prod_enc num_enc
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
               (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__2 (x_v : List (Nat × spt Nat)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR
    (fun v0 v1 =>
      app_list.Append
        (prod_enc num_enc
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
            if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
          v0)
        v1)
    x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__1 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc mlstring_enc (prod_enc num_enc num_enc) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__1 (x_v : List (mlstring × Nat × Nat)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc mlstring_enc (prod_enc num_enc num_enc) v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_prod_enc__11 x_v x_e =
    FOLDR (λv0 v1. Append (prod_enc num_enc clos_known_val_approx_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__11 (x_v : List (Nat × val_approx)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc clos_known_val_approx_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_Append_prod_enc__10 x_v x_e = FOLDR (λv0 v1. Append (prod_enc num_enc unit_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_prod_enc__10 (x_v : List (Nat × Unit)) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (prod_enc num_enc unit_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_option_en x_v x_e =
    FOLDR
      (λv0 v1.
         Append
           (option_enc
              (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
               (λv2. if wf v2 then INL (toAList v2) else INR v2)) v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_option_en (x_v : List (Option (spt Nat))) (x_e : app_list Nat) : app_list Nat :=
  FOLDR
    (fun v0 v1 =>
      app_list.Append
        (option_enc
          (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
            if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
          v0)
        v1)
    x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_Append_mlstring_ x_v x_e = FOLDR (λv0 v1. Append (mlstring_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_mlstring_ (x_v : List mlstring) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (mlstring_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e.
    FOLDR_lam_lam_Append_lab_to_ta x_v x_e = FOLDR (λv0 v1. Append (lab_to_target_shmem_info_num_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_lab_to_ta (x_v : List shmem_info_num) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (lab_to_target_shmem_info_num_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_Append_ffi_ffina x_v x_e = FOLDR (λv0 v1. Append (ffi_ffiname_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_ffi_ffina (x_v : List ffiname) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (ffi_ffiname_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e. FOLDR_lam_lam_Append_char_enc_ x_v x_e = FOLDR (λv0 v1. Append (char_enc v0) v1) x_e x_v -/
def FOLDR_lam_lam_Append_char_enc_ (x_v : List char) (x_e : app_list Nat) : app_list Nat :=
  FOLDR (fun v0 v1 => app_list.Append (char_enc v0) v1) x_e x_v

/- HOL4: ∀x_v x_e. FOLDL_emit_symbol_Nil x_v x_e = FOLDL emit_symbol x_e x_v -/
def FOLDL_emit_symbol_Nil {α : Type} (x_v : List (α × mlstring × Nat × Nat)) (x_e : app_list mlstring) : app_list mlstring :=
  FOLDL «export».emit_symbol x_e x_v

/- HOL4: ∀cv_v. cv_flat_pattern_recordtype.config.seldef.pat_heuristic cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_flat_pattern_recordtype.config.seldef.pat_heuristic (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀x_v. FILTER_not_skip x_v = FILTER not_skip x_v -/
def FILTER_not_skip (x_v : List line) : List line := FILTER not_skip x_v

/- HOL4: ∀x_v. FILTER_lam_pair_CASE_lam_lam__ x_v = FILTER (λv1. case v1 of (v2,v3) => ¬EVEN v2 ∧ ¬EVEN v3) x_v -/
def FILTER_lam_pair_CASE_lam_lam__ (x_v : List (Nat × Nat)) : List (Nat × Nat) :=
  FILTER
    (fun v1 =>
      match v1 with
      | (v2, v3) => ¬EVEN v2 ∧ ¬EVEN v3)
    x_v

/- HOL4: ∀x_v y_ds y_cs.
    FILTER_lam_pair_CASE_lam_lam___3 x_v y_ds y_cs =
    FILTER (λv0. case v0 of (v1,v2) => ALOOKUP y_cs.store_to_eq v1 = SOME v2 ∧ ALOOKUP y_ds.store_to_eq v1 = SOME v2)
      x_v -/
def FILTER_lam_pair_CASE_lam_lam___3 (x_v : List (store_name × Nat)) (y_ds : copy_state) (y_cs : copy_state) : List (store_name × Nat) :=
  FILTER
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        ALOOKUP (word_copy.recordtype.copy_state.seldef.store_to_eq y_cs) v1 = some v2 ∧
          ALOOKUP (word_copy.recordtype.copy_state.seldef.store_to_eq y_ds) v1 = some v2)
    x_v

/- HOL4: ∀x_v y_v0. FILTER_lam_pair_CASE_lam_lam___2 x_v y_v0 = FILTER (λv2. case v2 of (v3,v4) => v3 ≠ y_v0) x_v -/
def FILTER_lam_pair_CASE_lam_lam___2 (x_v : List (store_name × Nat)) (y_v0 : store_name) : List (store_name × Nat) :=
  FILTER
    (fun v2 =>
      match v2 with
      | (v3, _) => ¬v3 = y_v0)
    x_v

/- HOL4: ∀x_v y_d2.
    FILTER_lam_pair_CASE_lam_lam___1 x_v y_d2 =
    FILTER (λv0. case v0 of (v1,v2) => ALOOKUP y_d2.gets_mem v1 = SOME v2) x_v -/
def FILTER_lam_pair_CASE_lam_lam___1 (x_v : List (store_name × Nat)) (y_d2 : knowledge) : List (store_name × Nat) :=
  FILTER
    (fun v0 =>
      match v0 with
      | (v1, v2) => ALOOKUP (word_cse.recordtype.knowledge.seldef.gets_mem y_d2) v1 = some v2)
    x_v

end backend_cv
