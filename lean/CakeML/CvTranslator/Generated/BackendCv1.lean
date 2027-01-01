import CakeML.CvTranslator.Generated.ToDataCv5
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.BasisCv
import CakeML.Basis.Pure.BasisCvSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.LabFilter
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Compiler.Backend.Serialiser.NumListEncDec
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.CvStd
import CakeML.CvTranslator.ToDataCv
import CakeML.Misc.Misc
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.Proofs.SourceCv
import CakeML.Semantics.SemanticPrimitives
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


/- HOL4: ∀cv_n. cv_num_list_enc_dec_num_enc cv_n = cv$Pair (cv$Num 0) (cv$Pair cv_n (cv$Num 0)) -/
def cv_num_list_enc_dec_num_enc (cv_n : cv) : cv := cv.Pair (cv.Num 0) (cv.Pair cv_n (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_num_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_num_list_enc_dec_num_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_num_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_num_list_enc_dec_num_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc_ cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_num_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc_ (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc_ (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_num_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc_ (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_num_ cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc_ cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_num_ (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc_ cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_num_list_enc_dec_spt_depth cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_add
               (cv_max (cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd cv_v)))
                  (cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1))
            (cv_add
               (cv_max (cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd cv_v)))
                  (cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd cv_v)))) (cv$Num 1))) (cv$Num 0)) (cv$Num 0) -/
def cv_num_list_enc_dec_spt_depth (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_add
          (cv_max (cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd cv_v)))
            (cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv.Num 1))
        (cv_add
          (cv_max (cv_num_list_enc_dec_spt_depth (cv_fst (cv_snd cv_v)))
            (cv_num_list_enc_dec_spt_depth (cv_snd (cv_snd cv_v))))
          (cv.Num 1)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_num_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_num_enc (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_num_enc (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_num_enc (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_num_enc (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv_num_list_enc_dec_num_enc (cv_snd cv_x_v)))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_num_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_num_enc (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_num_enc (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_num_enc (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_num_enc (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv_num_list_enc_dec_num_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_num_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1) (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_num_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_num_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1) (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_num_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_num_enc cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_num_ (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_num_enc (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_num_ (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num_ cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv_spt_enc''_num_enc (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_num_ (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num_ (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv_spt_enc''_num_enc (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_num_ (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_num_tree_enc_dec_num_tree_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv_fst (cv_fst cv_v)) (cv$Pair (cv_LENGTH (cv_snd (cv_fst cv_v))) (cv$Num 0))))
                     (cv_num_tree_enc_dec_num_tree_enc' (cv_snd (cv_fst cv_v)))))
               (cv_num_tree_enc_dec_num_tree_enc' (cv_snd cv_v)))) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_num_tree_enc_dec_num_tree_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_fst (cv_fst cv_v)) (cv.Pair (cv_LENGTH (cv_snd (cv_fst cv_v))) (cv.Num 0))))
              (cv_num_tree_enc_dec_num_tree_enc' (cv_snd (cv_fst cv_v)))))
          (cv_num_tree_enc_dec_num_tree_enc' (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_t. cv_num_tree_enc_dec_num_tree_enc cv_t = cv_num_tree_enc_dec_num_tree_enc' (cv$Pair cv_t (cv$Num 0)) -/
def cv_num_tree_enc_dec_num_tree_enc (cv_t : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc' (cv.Pair cv_t (cv.Num 0))

/- HOL4: ∀cv_c. cv_num_tree_enc_dec_chr_enc' cv_c = cv$Pair cv_c (cv$Num 0) -/
def cv_num_tree_enc_dec_chr_enc' (cv_c : cv) : cv := cv.Pair cv_c (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_chr_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_num_tree_enc_dec_chr_enc' (cv_fst cv_x_v)) (cv_MAP_chr_enc' (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_chr_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_num_tree_enc_dec_chr_enc' (cv_fst cv_x_v)) (cv_MAP_chr_enc' (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_xs. cv_list_enc'_chr_enc' cv_x_xs = cv$Pair (cv$Num 0) (cv_MAP_chr_enc' cv_x_xs) -/
def cv_list_enc'_chr_enc' (cv_x_xs : cv) : cv := cv.Pair (cv.Num 0) (cv_MAP_chr_enc' cv_x_xs)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_mlstring_enc' cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_list_enc'_chr_enc' (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0) -/
def cv_backend_enc_dec_mlstring_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_list_enc'_chr_enc' (cv_snd cv_v)) (cv.Num 0))) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_mlstring_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_fst cv_x_v)) (cv_MAP_mlstring_enc' (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_mlstring_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_fst cv_x_v)) (cv_MAP_mlstring_enc' (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_n. cv_num_tree_enc_dec_num_enc' cv_n = cv$Pair cv_n (cv$Num 0) -/
def cv_num_tree_enc_dec_num_enc' (cv_n : cv) : cv := cv.Pair cv_n (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_backend_common_tra_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                  (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                  (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
               (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))))
      (cv$Pair (cv$Num 3) (cv$Num 0)) -/
def cv_backend_enc_dec_backend_common_tra_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))))
    (cv.Pair (cv.Num 3) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_thunk_mode_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_ast_thunk_mode_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_thunk_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv$Pair (cv$Num 0) (cv$Pair (cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv$Pair (cv$Num 2) (cv$Num 0)) -/
def cv_backend_enc_dec_ast_thunk_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Pair (cv.Num 0) (cv.Pair (cv_backend_enc_dec_ast_thunk_mode_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv.Pair (cv.Num 2) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_opb_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 3) (cv$Num 0)) (cv$Pair (cv$Num 2) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_ast_opb_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_test_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_ast_test_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_MAP_num_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst cv_x_v)) (cv_MAP_num_enc' (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_num_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst cv_x_v)) (cv_MAP_num_enc' (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_xs. cv_list_enc'_num_enc' cv_x_xs = cv$Pair (cv$Num 0) (cv_MAP_num_enc' cv_x_xs) -/
def cv_list_enc'_num_enc' (cv_x_xs : cv) : cv := cv.Pair (cv.Num 0) (cv_MAP_num_enc' cv_x_xs)

/- HOL4: ∀cv_n.
    cv_num_tree_enc_dec_int_enc' cv_n =
    cv_if (cv_int_lt cv_n (cv$Num 0))
      (cv$Pair (cv_abs (cv_int_add (cv$Num 0) (cv_int_neg cv_n))) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 0)) (cv$Num 0)))
      (cv$Pair (cv_abs cv_n) (cv$Num 0)) -/
def cv_num_tree_enc_dec_int_enc' (cv_n : cv) : cv :=
  cv_if (cv_int_lt cv_n (cv.Num 0))
    (cv.Pair (cv_abs (cv_int_add (cv.Num 0) (cv_int_neg cv_n))) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 0)) (cv.Num 0)))
    (cv.Pair (cv_abs cv_n) (cv.Num 0))

/- HOL4: ∀cv_n. cv_num_tree_enc_dec_word64_enc' cv_n = cv$Pair cv_n (cv$Num 0) -/
def cv_num_tree_enc_dec_word64_enc' (cv_n : cv) : cv := cv.Pair cv_n (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_const_part_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv$Pair (cv$Num 3) (cv$Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv_if (cv_ispair cv_v)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                  (cv$Pair (cv_list_enc'_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))) (cv$Num 0))) -/
def cv_backend_enc_dec_closLang_const_part_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv.Pair (cv.Num 3) (cv.Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv_if (cv_ispair cv_v)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_list_enc'_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
        (cv.Num 0)))

/- HOL4: (∀cv_v.
     cv_const_enc_aux cv_v =
     cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
          (cv$Pair (cv$Num 3) (cv$Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv$Num 0)))
          (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0))))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv$Num 0)))
          (cv_if (cv_ispair cv_v)
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_const_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv$Num 0)))) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_const_enc_aux_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_const_enc_aux (cv_fst cv_v)) (cv_const_enc_aux_list (cv_snd cv_v))) (cv$Num 0) -/
mutual
def cv_const_enc_aux (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv.Pair (cv.Num 3) (cv.Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv_if (cv_ispair cv_v)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv_const_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
        (cv.Num 0)))
def cv_const_enc_aux_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_const_enc_aux (cv_fst cv_v)) (cv_const_enc_aux_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_x_v.
    cv_MAP_closLang_const_part_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_backend_enc_dec_closLang_const_part_enc' (cv_fst cv_x_v))
         (cv_MAP_closLang_const_part_enc' (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_closLang_const_part_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_backend_enc_dec_closLang_const_part_enc' (cv_fst cv_x_v))
      (cv_MAP_closLang_const_part_enc' (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_xs. cv_list_enc'_closLang_const_part_ cv_x_xs = cv$Pair (cv$Num 0) (cv_MAP_closLang_const_part_enc' cv_x_xs) -/
def cv_list_enc'_closLang_const_part_ (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 0) (cv_MAP_closLang_const_part_enc' cv_x_xs)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_block_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv$Pair (cv$Num 17) (cv$Pair (cv_list_enc'_closLang_const_part_ (cv_snd cv_v)) (cv$Num 0)))
                  (cv$Pair (cv$Num 16) (cv$Pair (cv_backend_enc_dec_closLang_const_part_enc' (cv_snd cv_v)) (cv$Num 0))))
               (cv$Pair (cv$Num 12) (cv$Pair (cv_const_enc_aux (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                  (cv$Pair (cv$Num 10) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0)))
                  (cv$Pair (cv$Num 9) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))))
               (cv$Pair (cv$Num 6) (cv$Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd cv_v)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                  (cv$Pair (cv$Num 4) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0)))
                  (cv$Pair (cv$Num 3) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 8) cv_v)
         (cv_if (cv_lt (cv$Num 13) cv_v)
            (cv_if (cv_lt (cv$Num 14) cv_v) (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 14) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 11) cv_v) (cv$Pair (cv$Num 13) (cv$Num 0)) (cv$Pair (cv$Num 11) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 5) cv_v)
            (cv_if (cv_lt (cv$Num 7) cv_v) (cv$Pair (cv$Num 8) (cv$Num 0)) (cv$Pair (cv$Num 7) (cv$Num 0)))
            (cv$Pair (cv$Num 5) (cv$Num 0)))) -/
def cv_backend_enc_dec_closLang_block_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
            (cv.Pair (cv.Num 17) (cv.Pair (cv_list_enc'_closLang_const_part_ (cv_snd cv_v)) (cv.Num 0)))
            (cv.Pair (cv.Num 16) (cv.Pair (cv_backend_enc_dec_closLang_const_part_enc' (cv_snd cv_v)) (cv.Num 0))))
          (cv.Pair (cv.Num 12) (cv.Pair (cv_const_enc_aux (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
            (cv.Pair (cv.Num 10) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
            (cv.Pair (cv.Num 9) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0))))
          (cv.Pair (cv.Num 6) (cv.Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv.Pair (cv.Num 4) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
            (cv.Pair (cv.Num 3) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0))))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 8) cv_v)
      (cv_if (cv_lt (cv.Num 13) cv_v)
        (cv_if (cv_lt (cv.Num 14) cv_v) (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 14) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 11) cv_v) (cv.Pair (cv.Num 13) (cv.Num 0)) (cv.Pair (cv.Num 11) (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 5) cv_v)
        (cv_if (cv_lt (cv.Num 7) cv_v) (cv.Pair (cv.Num 8) (cv.Num 0)) (cv.Pair (cv.Num 7) (cv.Num 0)))
        (cv.Pair (cv.Num 5) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_glob_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
         (cv$Pair (cv$Num 2) (cv$Num 0))) -/
def cv_backend_enc_dec_closLang_glob_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
      (cv.Pair (cv.Num 2) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_backend_common_smallnum_op_enc' cv_v =
    cv_if (cv_lt (cv$Num 4) cv_v)
      (cv_if (cv_lt (cv$Num 6) cv_v)
         (cv_if (cv_lt (cv$Num 7) cv_v)
            (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Pair (cv$Num 9) (cv$Num 0)) (cv$Pair (cv$Num 8) (cv$Num 0)))
            (cv$Pair (cv$Num 7) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 5) cv_v) (cv$Pair (cv$Num 6) (cv$Num 0)) (cv$Pair (cv$Num 5) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 1) cv_v)
         (cv_if (cv_lt (cv$Num 2) cv_v)
            (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
            (cv$Pair (cv$Num 2) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_backend_enc_dec_backend_common_smallnum_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) cv_v)
    (cv_if (cv_lt (cv.Num 6) cv_v)
      (cv_if (cv_lt (cv.Num 7) cv_v)
        (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Pair (cv.Num 9) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Num 0)))
        (cv.Pair (cv.Num 7) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 5) cv_v) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v)
        (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
        (cv.Pair (cv.Num 2) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v. cv_num_tree_enc_dec_bool_enc' cv_v = cv_if cv_v (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_num_tree_enc_dec_bool_enc' (cv_v : cv) : cv :=
  cv_if cv_v (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_int_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
            (cv$Pair (cv$Num 11) (cv$Pair (cv_backend_enc_dec_backend_common_smallnum_op_enc' (cv_snd cv_v)) (cv$Num 0)))
            (cv$Pair (cv$Num 10) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0))))
         (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 4) cv_v)
         (cv_if (cv_lt (cv$Num 6) cv_v)
            (cv_if (cv_lt (cv$Num 7) cv_v)
               (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Pair (cv$Num 9) (cv$Num 0)) (cv$Pair (cv$Num 8) (cv$Num 0)))
               (cv$Pair (cv$Num 7) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 5) cv_v) (cv$Pair (cv$Num 6) (cv$Num 0)) (cv$Pair (cv$Num 5) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 2) cv_v)
            (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 1) cv_v) (cv$Pair (cv$Num 2) (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 0))))) -/
def cv_backend_enc_dec_closLang_int_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
        (cv.Pair (cv.Num 11) (cv.Pair (cv_backend_enc_dec_backend_common_smallnum_op_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 10) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0))))
      (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 4) cv_v)
      (cv_if (cv_lt (cv.Num 6) cv_v)
        (cv_if (cv_lt (cv.Num 7) cv_v)
          (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Pair (cv.Num 9) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Num 0)))
          (cv.Pair (cv.Num 7) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 5) cv_v) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 2) cv_v)
        (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 1) cv_v) (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_mem_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
               (cv$Pair (cv$Num 24)
                  (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
               (cv$Pair (cv$Num 23) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
               (cv$Pair (cv$Num 19)
                  (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
               (cv$Pair (cv$Num 14) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
               (cv$Pair (cv$Num 13) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 7) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv$Pair (cv$Num 5) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0)))))
      (cv_if (cv_lt (cv$Num 11) cv_v)
         (cv_if (cv_lt (cv$Num 18) cv_v)
            (cv_if (cv_lt (cv$Num 22) cv_v)
               (cv_if (cv_lt (cv$Num 25) cv_v)
                  (cv_if (cv_lt (cv$Num 26) cv_v) (cv$Pair (cv$Num 27) (cv$Num 0)) (cv$Pair (cv$Num 26) (cv$Num 0)))
                  (cv$Pair (cv$Num 25) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 20) cv_v)
                  (cv_if (cv_lt (cv$Num 21) cv_v) (cv$Pair (cv$Num 22) (cv$Num 0)) (cv$Pair (cv$Num 21) (cv$Num 0)))
                  (cv$Pair (cv$Num 20) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 15) cv_v)
               (cv_if (cv_lt (cv$Num 16) cv_v)
                  (cv_if (cv_lt (cv$Num 17) cv_v) (cv$Pair (cv$Num 18) (cv$Num 0)) (cv$Pair (cv$Num 17) (cv$Num 0)))
                  (cv$Pair (cv$Num 16) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 12) cv_v) (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 12) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 4) cv_v)
            (cv_if (cv_lt (cv$Num 8) cv_v)
               (cv_if (cv_lt (cv$Num 9) cv_v)
                  (cv_if (cv_lt (cv$Num 10) cv_v) (cv$Pair (cv$Num 11) (cv$Num 0)) (cv$Pair (cv$Num 10) (cv$Num 0)))
                  (cv$Pair (cv$Num 9) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Pair (cv$Num 8) (cv$Num 0)) (cv$Pair (cv$Num 6) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 1) cv_v)
               (cv_if (cv_lt (cv$Num 2) cv_v)
                  (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 2) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)))))) -/
def cv_backend_enc_dec_closLang_mem_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
          (cv.Pair (cv.Num 24)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          (cv.Pair (cv.Num 23) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
          (cv.Pair (cv.Num 19)
            (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_opb_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          (cv.Pair (cv.Num 14) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 13) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 7) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv.Pair (cv.Num 5) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0)))))
    (cv_if (cv_lt (cv.Num 11) cv_v)
      (cv_if (cv_lt (cv.Num 18) cv_v)
        (cv_if (cv_lt (cv.Num 22) cv_v)
          (cv_if (cv_lt (cv.Num 25) cv_v)
            (cv_if (cv_lt (cv.Num 26) cv_v) (cv.Pair (cv.Num 27) (cv.Num 0)) (cv.Pair (cv.Num 26) (cv.Num 0)))
            (cv.Pair (cv.Num 25) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 20) cv_v)
            (cv_if (cv_lt (cv.Num 21) cv_v) (cv.Pair (cv.Num 22) (cv.Num 0)) (cv.Pair (cv.Num 21) (cv.Num 0)))
            (cv.Pair (cv.Num 20) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 15) cv_v)
          (cv_if (cv_lt (cv.Num 16) cv_v)
            (cv_if (cv_lt (cv.Num 17) cv_v) (cv.Pair (cv.Num 18) (cv.Num 0)) (cv.Pair (cv.Num 17) (cv.Num 0)))
            (cv.Pair (cv.Num 16) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 12) cv_v) (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 12) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 4) cv_v)
        (cv_if (cv_lt (cv.Num 8) cv_v)
          (cv_if (cv_lt (cv.Num 9) cv_v)
            (cv_if (cv_lt (cv.Num 10) cv_v) (cv.Pair (cv.Num 11) (cv.Num 0)) (cv.Pair (cv.Num 10) (cv.Num 0)))
            (cv.Pair (cv.Num 9) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Pair (cv.Num 8) (cv.Num 0)) (cv.Pair (cv.Num 6) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 1) cv_v)
          (cv_if (cv_lt (cv.Num 2) cv_v)
            (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 2) (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_shift_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 3) (cv$Num 0)) (cv$Pair (cv$Num 2) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_ast_shift_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_word_size_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_ast_word_size_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_backend_common_opw_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
         (cv$Pair (cv$Num 2) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_backend_common_opw_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
      (cv.Pair (cv.Num 2) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_fpSem_fp_bop_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Pair (cv$Num 3) (cv$Num 0)) (cv$Pair (cv$Num 2) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_fpSem_fp_bop_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Pair (cv.Num 3) (cv.Num 0)) (cv.Pair (cv.Num 2) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_fpSem_fp_cmp_enc' cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v)
         (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 4) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
         (cv$Pair (cv$Num 2) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_backend_enc_dec_fpSem_fp_cmp_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v)
      (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 4) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
      (cv.Pair (cv.Num 2) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v. cv_backend_enc_dec_fpSem_fp_top_enc' cv_v = cv$Pair (cv$Num 0) (cv$Num 0) -/
def cv_backend_enc_dec_fpSem_fp_top_enc' (cv_v : cv) : cv := cv.Pair (cv.Num 0) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_fpSem_fp_uop_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v)
      (cv_if (cv_lt (cv$Num 1) cv_v) (cv$Pair (cv$Num 2) (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 0)))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_fpSem_fp_uop_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v)
    (cv_if (cv_lt (cv.Num 1) cv_v) (cv.Pair (cv.Num 2) (cv.Num 0)) (cv.Pair (cv.Num 1) (cv.Num 0)))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_word_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                  (cv$Pair (cv$Num 10) (cv$Pair (cv_backend_enc_dec_fpSem_fp_top_enc' (cv_snd cv_v)) (cv$Num 0)))
                  (cv$Pair (cv$Num 9) (cv$Pair (cv_backend_enc_dec_fpSem_fp_bop_enc' (cv_snd cv_v)) (cv$Num 0))))
               (cv$Pair (cv$Num 8) (cv$Pair (cv_backend_enc_dec_fpSem_fp_uop_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv$Pair (cv$Num 7) (cv$Pair (cv_backend_enc_dec_fpSem_fp_cmp_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 6) (cv$Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_shift_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_shift_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_backend_common_opw_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Pair (cv$Num 5) (cv$Num 0)) (cv$Pair (cv$Num 4) (cv$Num 0))) -/
def cv_backend_enc_dec_closLang_word_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
            (cv.Pair (cv.Num 10) (cv.Pair (cv_backend_enc_dec_fpSem_fp_top_enc' (cv_snd cv_v)) (cv.Num 0)))
            (cv.Pair (cv.Num 9) (cv.Pair (cv_backend_enc_dec_fpSem_fp_bop_enc' (cv_snd cv_v)) (cv.Num 0))))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_backend_enc_dec_fpSem_fp_uop_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv.Pair (cv.Num 7) (cv.Pair (cv_backend_enc_dec_fpSem_fp_cmp_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 6) (cv.Pair (cv_num_tree_enc_dec_bool_enc' (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_shift_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_shift_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_backend_common_opw_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Pair (cv.Num 5) (cv.Num 0)) (cv.Pair (cv.Num 4) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_closLang_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv$Pair (cv$Num 8) (cv$Pair (cv_backend_enc_dec_ast_thunk_op_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 6) (cv$Pair (cv_backend_enc_dec_closLang_mem_op_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv$Pair (cv$Num 5) (cv$Pair (cv_backend_enc_dec_closLang_glob_op_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 4) (cv$Pair (cv_backend_enc_dec_closLang_block_op_enc' (cv_snd cv_v)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv$Pair (cv$Num 3) (cv$Pair (cv_backend_enc_dec_closLang_word_op_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_closLang_int_op_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))))))
      (cv$Pair (cv$Num 7) (cv$Num 0)) -/
def cv_backend_enc_dec_closLang_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_backend_enc_dec_ast_thunk_op_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 6) (cv.Pair (cv_backend_enc_dec_closLang_mem_op_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv.Pair (cv.Num 5) (cv.Pair (cv_backend_enc_dec_closLang_glob_op_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 4) (cv.Pair (cv_backend_enc_dec_closLang_block_op_enc' (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3) (cv.Pair (cv_backend_enc_dec_closLang_word_op_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_closLang_int_op_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0))))))
    (cv.Pair (cv.Num 7) (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_option_enc'_list_enc'_num_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Num 1) (cv$Pair (cv_list_enc'_num_enc' (cv_snd cv_x_v)) (cv$Num 0)))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_option_enc'_list_enc'_num_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Num 1) (cv.Pair (cv_list_enc'_num_enc' (cv_snd cv_x_v)) (cv.Num 0)))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_option_enc'_num_enc' cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_x_v)) (cv$Num 0)))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_option_enc'_num_enc' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_x_v)) (cv.Num 0)))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: (∀cv_v.
     cv_closLang_exp_enc_aux cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
                (cv$Pair (cv$Num 10)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv$Pair (cv$Num 0) (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Num 0)))))
                (cv$Pair (cv$Num 9)
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_MAP_mlstring_enc' (cv_fst (cv_snd cv_v))))
                      (cv$Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv_closLang_exp_enc_aux_list1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                               (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv$Num 0))))))))
             (cv$Pair (cv$Num 8)
                (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv$Num 0))))))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
                (cv$Pair (cv$Num 6)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))))))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
                (cv$Pair (cv$Num 3)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_closLang_exp_enc_aux_list (cv_fst (cv_snd (cv_snd cv_v)))))
                      (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0)
                   (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))) (cv$Num 0))))) ∧
  (∀cv_v.
     cv_closLang_exp_enc_aux_list cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv_closLang_exp_enc_aux (cv_fst cv_v)) (cv_closLang_exp_enc_aux_list (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_closLang_exp_enc_aux_list1 cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_fst cv_v)))
                  (cv$Pair (cv_closLang_exp_enc_aux (cv_snd (cv_fst cv_v))) (cv$Num 0))))
            (cv_closLang_exp_enc_aux_list1 (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_closLang_exp_enc_aux : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            cv.Pair (cv.Num 10)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Pair (cv.Num 0) (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Num 0))))
          else
            cv.Pair (cv.Num 9)
              (cv.Pair (cv.Pair (cv.Num 0) (cv_MAP_mlstring_enc' (cv_fst (cv_snd cv_v))))
                (cv.Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv_closLang_exp_enc_aux_list1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                      (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))))))
        else
          cv.Pair (cv.Num 8)
            (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_option_enc'_list_enc'_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))))))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv.Pair (cv.Num 7)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Num 0)))))
          else
            cv.Pair (cv.Num 6)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair (cv.Pair (cv.Num 0) (cv_closLang_exp_enc_aux_list (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Num 0)))))
        else
          cv.Pair (cv.Num 5)
            (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv.Num 0)))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
          else
            cv.Pair (cv.Num 3)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv.Num 0)))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv_closLang_exp_enc_aux_list (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))
        else
          cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
            (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_closLang_exp_enc_aux_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      cv.Pair (cv_closLang_exp_enc_aux (cv_fst cv_v)) (cv_closLang_exp_enc_aux_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_closLang_exp_enc_aux_list1 : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv.Pair
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_fst cv_v)))
              (cv.Pair (cv_closLang_exp_enc_aux (cv_snd (cv_fst cv_v))) (cv.Num 0))))
          (cv_closLang_exp_enc_aux_list1 (cv_snd cv_v))
      else cv.Num 0
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: (∀cv_v.
     cv_val_approx_enc_aux cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3) (cv$Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv$Num 0)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_val_approx_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                         (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
             (cv$Pair (cv$Num 0)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Pair (cv$Num 5) (cv$Num 0)) (cv$Pair (cv$Num 4) (cv$Num 0)))) ∧
  ∀cv_v.
    cv_val_approx_enc_aux_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_val_approx_enc_aux (cv_fst cv_v)) (cv_val_approx_enc_aux_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_val_approx_enc_aux (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv.Pair (cv.Num 3) (cv.Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv.Pair (cv.Num 0) (cv_val_approx_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv_closLang_exp_enc_aux (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Pair (cv.Num 5) (cv.Num 0)) (cv.Pair (cv.Num 4) (cv.Num 0)))
def cv_val_approx_enc_aux_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_val_approx_enc_aux (cv_fst cv_v)) (cv_val_approx_enc_aux_list (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_clos_known_val_approx_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_val_approx_enc_aux cv_arg) -/
def cv_backend_enc_dec_clos_known_val_approx_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_val_approx_enc_aux cv_arg)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_clos_known_va cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
            (cv_backend_enc_dec_clos_known_val_approx_enc (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_prod_enc_num_enc_clos_known_va (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
        (cv_backend_enc_dec_clos_known_val_approx_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__11 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_clos_known_va (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__11 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__11 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_clos_known_va (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__11 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_clos cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__11 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_clos (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__11 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_clos_known_val_approx cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_clos_known_val_approx (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_backend_enc_dec_clos_known_val_approx_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_clos_known_val_approx (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_clos_known_val_approx (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_clos_known_val_approx (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_backend_enc_dec_clos_known_val_approx_enc (cv_snd cv_x_v)))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_clos_known_val_approx (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_clos_known_val_approx (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_backend_enc_dec_clos_known_val_approx_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_clos_known_val_approx (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_clos_known_val_approx (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_clos_known_val_approx (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_backend_enc_dec_clos_known_val_approx_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_clos cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_clos_known_val_approx (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_clos (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_clos_known_val_approx (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_clos_known_val_appro cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_clos (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_clos_known_val_appro (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_clos (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__8 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_clos_known_val_appro (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_clos (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__8 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_clos_known_val_appro (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_clos (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_n. cv_num_list_enc_dec_unit_enc cv_n = cv$Pair (cv$Num 0) (cv$Num 0) -/
def cv_num_list_enc_dec_unit_enc (cv_n : cv) : cv := cv.Pair (cv.Num 0) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_unit_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_num_list_enc_dec_unit_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_unit_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_num_list_enc_dec_unit_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__10 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_unit_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__10 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__10 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_unit_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__10 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_unit cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__10 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_unit (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__10 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_unit_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_unit_enc (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_num_list_enc_dec_unit_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_unit_enc (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_unit_enc (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_unit_enc (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv_num_list_enc_dec_unit_enc (cv_snd cv_x_v)))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_unit_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_unit_enc (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_num_list_enc_dec_unit_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_unit_enc (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_unit_enc (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_unit_enc (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv_num_list_enc_dec_unit_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_unit cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1) (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_unit_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_unit (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1) (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_unit_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_unit_enc cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_unit (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_unit_enc (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_unit (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__7 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv_spt_enc''_unit_enc (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_unit (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__7 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv_spt_enc''_unit_enc (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_unit (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: (∀cv_v.
     cv_bvl_exp_enc_aux cv_v =
     cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv$Pair (cv$Num 0) (cv_bvl_exp_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv$Pair (cv$Num 0) (cv_bvl_exp_enc_aux_list (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv$Pair (cv$Num 5) (cv$Pair (cv_bvl_exp_enc_aux (cv_snd cv_v)) (cv$Num 0)))
             (cv$Pair (cv$Num 4)
                (cv$Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv$Pair (cv$Num 3) (cv$Pair (cv_bvl_exp_enc_aux (cv_snd cv_v)) (cv$Num 0)))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv$Pair (cv$Num 0) (cv_bvl_exp_enc_aux_list (cv_fst (cv_snd cv_v))))
                   (cv$Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_bvl_exp_enc_aux_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_bvl_exp_enc_aux (cv_fst cv_v)) (cv_bvl_exp_enc_aux_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvl_exp_enc_aux (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv_bvl_exp_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_option_enc'_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Pair (cv.Num 0) (cv_bvl_exp_enc_aux_list (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5) (cv.Pair (cv_bvl_exp_enc_aux (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 4)
          (cv.Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv.Pair (cv.Num 3) (cv.Pair (cv_bvl_exp_enc_aux (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Pair (cv.Num 0) (cv_bvl_exp_enc_aux_list (cv_fst (cv_snd cv_v))))
            (cv.Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_bvl_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv_bvl_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Num 0))))
def cv_bvl_exp_enc_aux_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv_bvl_exp_enc_aux (cv_fst cv_v)) (cv_bvl_exp_enc_aux_list (cv_snd cv_v))) (cv.Num 0)
end

/- HOL4: ∀cv_arg. cv_backend_enc_dec_bvl_exp_enc cv_arg = cv_num_tree_enc_dec_num_tree_enc (cv_bvl_exp_enc_aux cv_arg) -/
def cv_backend_enc_dec_bvl_exp_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_bvl_exp_enc_aux cv_arg)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_bvl_exp_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_bvl_exp_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_bvl_exp_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_bvl_exp_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_prod_enc_num__2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_bvl_exp_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_prod_enc_num__2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_bvl_exp_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__8 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_prod_enc_num__2 (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__8 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__8 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_prod_enc_num__2 (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__8 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_prod_2 cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__8 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_prod_2 (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__8 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_prod_enc_num_enc_bvl_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_prod_enc_num_enc_bvl_exp_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_prod_enc_num_enc_bvl_exp_enc (cv_snd cv_x_v))))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_prod_enc_num_enc_bvl_exp_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_prod_enc_num_enc_bvl_exp_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_prod_2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_prod_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_prod_enc_num_enc_bvl_ (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_prod_enc_num_enc_bvl cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_prod_2 (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_prod_enc_num_enc_bvl (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_prod_2 (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__6 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_prod_enc_num_enc_bvl (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_prod_2 (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__6 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_prod_enc_num_enc_bvl (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_prod_2 (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: (∀cv_v.
     cv_bvi_exp_enc_aux cv_v =
     cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv$Pair (cv$Num 9) (cv$Pair (cv$Pair (cv$Num 0) (cv_bvi_exp_enc_aux_list (cv_snd cv_v))) (cv$Num 0)))
                (cv$Pair (cv$Num 8)
                   (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                      (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair
                               (cv$Pair (cv$Num 0)
                                  (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                               (cv$Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv$Num 0))))))))
             (cv$Pair (cv$Num 7)
                (cv$Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv$Pair (cv$Num 0) (cv_bvi_exp_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv$Pair (cv$Num 6)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
             (cv$Pair (cv$Num 5)
                (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                   (cv$Pair
                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                         (cv$Pair (cv$Num 1)
                            (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                         (cv$Pair (cv$Num 0) (cv$Num 0)))
                      (cv$Pair (cv$Pair (cv$Num 0) (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                         (cv$Pair
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                     (cv$Num 0))) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0))))))))
       (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
                (cv$Pair (cv$Num 4) (cv$Pair (cv_bvi_exp_enc_aux (cv_snd cv_v)) (cv$Num 0)))
                (cv$Pair (cv$Num 3) (cv$Pair (cv_bvi_exp_enc_aux (cv_snd cv_v)) (cv$Num 0))))
             (cv$Pair (cv$Num 2)
                (cv$Pair (cv$Pair (cv$Num 0) (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd cv_v))))
                   (cv$Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
          (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
             (cv$Pair (cv$Num 1)
                (cv$Pair (cv_bvi_exp_enc_aux (cv_fst (cv_snd cv_v)))
                   (cv$Pair (cv_bvi_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv$Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
             (cv_if (cv_ispair cv_v)
                (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0))))) ∧
  ∀cv_v.
    cv_bvi_exp_enc_aux_list cv_v =
    cv_if (cv_ispair cv_v) (cv$Pair (cv_bvi_exp_enc_aux (cv_fst cv_v)) (cv_bvi_exp_enc_aux_list (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_bvi_exp_enc_aux : cv → cv
  | cv_v =>
    if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv.Pair (cv.Num 9) (cv.Pair (cv.Pair (cv.Num 0) (cv_bvi_exp_enc_aux_list (cv_snd cv_v))) (cv.Num 0))
          else
            cv.Pair (cv.Num 8)
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair
                      (cv.Pair (cv.Num 0) (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                      (cv.Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))))))
        else
          cv.Pair (cv.Num 7)
            (cv.Pair (cv_backend_enc_dec_closLang_op_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv.Pair (cv.Num 0) (cv_bvi_exp_enc_aux_list (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
      else
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          cv.Pair (cv.Num 6)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0)))
        else
          cv.Pair (cv.Num 5)
            (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair
                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
                  (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Pair (cv.Pair (cv.Num 0) (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Pair
                    (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                      cv.Pair (cv.Num 1)
                        (cv.Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 0))
                    else cv.Pair (cv.Num 0) (cv.Num 0))
                    (cv.Num 0)))))
    else
      if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
            cv.Pair (cv.Num 4) (cv.Pair (cv_bvi_exp_enc_aux (cv_snd cv_v)) (cv.Num 0))
          else cv.Pair (cv.Num 3) (cv.Pair (cv_bvi_exp_enc_aux (cv_snd cv_v)) (cv.Num 0))
        else
          cv.Pair (cv.Num 2)
            (cv.Pair (cv.Pair (cv.Num 0) (cv_bvi_exp_enc_aux_list (cv_fst (cv_snd cv_v))))
              (cv.Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd cv_v))) (cv.Num 0)))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
          cv.Pair (cv.Num 1)
            (cv.Pair (cv_bvi_exp_enc_aux (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_bvi_exp_enc_aux (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_bvi_exp_enc_aux (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
        else
          cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_snd cv_v)) (cv.Num 0)))
            (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_bvi_exp_enc_aux_list : cv → cv
  | cv_v =>
    if h : c2b (cv_ispair cv_v) then cv.Pair (cv_bvi_exp_enc_aux (cv_fst cv_v)) (cv_bvi_exp_enc_aux_list (cv_snd cv_v))
    else cv.Num 0
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_arg. cv_backend_enc_dec_bvi_exp_enc cv_arg = cv_num_tree_enc_dec_num_tree_enc (cv_bvi_exp_enc_aux cv_arg) -/
def cv_backend_enc_dec_bvi_exp_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_bvi_exp_enc_aux cv_arg)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_bvi_exp_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_bvi_exp_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_bvi_exp_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_bvi_exp_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_prod_enc_num_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_bvi_exp_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_prod_enc_num_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_bvi_exp_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__7 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_prod_enc_num_ (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__7 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__7 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_prod_enc_num_ (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__7 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_prod cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__7 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_prod (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__7 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_prod_enc_num_enc_bvi_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair (cv_prod_enc_num_enc_bvi_exp_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_prod_enc_num_enc_bvi_exp_enc (cv_snd cv_x_v))))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_prod_enc_num_enc_bvi_exp_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_prod_enc_num_enc_bvi_exp_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_prod cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_prod (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_prod_enc_num_enc_bvi_ (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_prod_enc_num_enc_bvi cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_prod (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_prod_enc_num_enc_bvi (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_prod (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__5 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_prod_enc_num_enc_bvi (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_prod (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__5 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_prod_enc_num_enc_bvi (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_prod (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_n. cv_backend_enc_dec_word8_enc' cv_n = cv$Pair cv_n (cv$Num 0) -/
def cv_backend_enc_dec_word8_enc' (cv_n : cv) : cv := cv.Pair cv_n (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_lit_enc' cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (cv$Pair (cv$Num 5) (cv$Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv$Num 0)))
            (cv$Pair (cv$Num 4) (cv$Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv$Num 0))))
         (cv$Pair (cv$Num 3) (cv$Pair (cv_backend_enc_dec_word8_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0)))
            (cv$Pair (cv$Num 1) (cv$Pair (cv_num_tree_enc_dec_chr_enc' (cv_snd cv_v)) (cv$Num 0))))
         (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv$Num 0)))
            (cv$Num 0))) -/
def cv_backend_enc_dec_ast_lit_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 5) (cv.Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 4) (cv.Pair (cv_num_tree_enc_dec_word64_enc' (cv_snd cv_v)) (cv.Num 0))))
      (cv.Pair (cv.Num 3) (cv.Pair (cv_backend_enc_dec_word8_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 1) (cv.Pair (cv_num_tree_enc_dec_chr_enc' (cv_snd cv_v)) (cv.Num 0))))
      (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_num_tree_enc_dec_int_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_div_round_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_ast_div_round_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_arith_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (cv$Pair (cv$Num 13) (cv$Pair (cv_backend_enc_dec_ast_shift_enc' (cv_snd cv_v)) (cv$Num 0)))
            (cv$Pair (cv$Num 4) (cv$Pair (cv_backend_enc_dec_ast_div_round_enc' (cv_snd cv_v)) (cv$Num 0))))
         (cv$Pair (cv$Num 3) (cv$Pair (cv_backend_enc_dec_ast_div_round_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 6) cv_v)
         (cv_if (cv_lt (cv$Num 9) cv_v)
            (cv_if (cv_lt (cv$Num 10) cv_v)
               (cv_if (cv_lt (cv$Num 11) cv_v) (cv$Pair (cv$Num 12) (cv$Num 0)) (cv$Pair (cv$Num 11) (cv$Num 0)))
               (cv$Pair (cv$Num 10) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 7) cv_v)
               (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Pair (cv$Num 9) (cv$Num 0)) (cv$Pair (cv$Num 8) (cv$Num 0)))
               (cv$Pair (cv$Num 7) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 1) cv_v)
            (cv_if (cv_lt (cv$Num 2) cv_v)
               (cv_if (cv_lt (cv$Num 5) cv_v) (cv$Pair (cv$Num 6) (cv$Num 0)) (cv$Pair (cv$Num 5) (cv$Num 0)))
               (cv$Pair (cv$Num 2) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0))))) -/
def cv_backend_enc_dec_ast_arith_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair (cv.Num 13) (cv.Pair (cv_backend_enc_dec_ast_shift_enc' (cv_snd cv_v)) (cv.Num 0)))
        (cv.Pair (cv.Num 4) (cv.Pair (cv_backend_enc_dec_ast_div_round_enc' (cv_snd cv_v)) (cv.Num 0))))
      (cv.Pair (cv.Num 3) (cv.Pair (cv_backend_enc_dec_ast_div_round_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 6) cv_v)
      (cv_if (cv_lt (cv.Num 9) cv_v)
        (cv_if (cv_lt (cv.Num 10) cv_v)
          (cv_if (cv_lt (cv.Num 11) cv_v) (cv.Pair (cv.Num 12) (cv.Num 0)) (cv.Pair (cv.Num 11) (cv.Num 0)))
          (cv.Pair (cv.Num 10) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 7) cv_v)
          (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Pair (cv.Num 9) (cv.Num 0)) (cv.Pair (cv.Num 8) (cv.Num 0)))
          (cv.Pair (cv.Num 7) (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 1) cv_v)
        (cv_if (cv_lt (cv.Num 2) cv_v)
          (cv_if (cv_lt (cv.Num 5) cv_v) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0)))
          (cv.Pair (cv.Num 2) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_prim_type_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv$Pair (cv$Num 4) (cv$Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_snd cv_v)) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 1) cv_v)
         (cv_if (cv_lt (cv$Num 2) cv_v)
            (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Pair (cv$Num 5) (cv$Num 0)) (cv$Pair (cv$Num 3) (cv$Num 0)))
            (cv$Pair (cv$Num 2) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_backend_enc_dec_ast_prim_type_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 4) (cv.Pair (cv_backend_enc_dec_ast_word_size_enc' (cv_snd cv_v)) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v)
        (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Pair (cv.Num 5) (cv.Num 0)) (cv.Pair (cv.Num 3) (cv.Num 0)))
        (cv.Pair (cv.Num 2) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ast_op_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 53) (cv_fst cv_v))
               (cv$Pair (cv$Num 56) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 53) (cv$Pair (cv_backend_enc_dec_ast_thunk_op_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv_backend_enc_dec_ast_test_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
               (cv$Pair (cv$Num 2) (cv$Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd cv_v)) (cv$Num 0)))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_ast_arith_enc' (cv_snd cv_v)) (cv$Num 0))))
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv_backend_enc_dec_ast_arith_enc' (cv_fst (cv_snd cv_v)))
                  (cv$Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 30) cv_v)
         (cv_if (cv_lt (cv$Num 43) cv_v)
            (cv_if (cv_lt (cv$Num 49) cv_v)
               (cv_if (cv_lt (cv$Num 52) cv_v)
                  (cv_if (cv_lt (cv$Num 55) cv_v)
                     (cv_if (cv_lt (cv$Num 57) cv_v) (cv$Pair (cv$Num 58) (cv$Num 0)) (cv$Pair (cv$Num 57) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 54) cv_v) (cv$Pair (cv$Num 55) (cv$Num 0)) (cv$Pair (cv$Num 54) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 50) cv_v)
                     (cv_if (cv_lt (cv$Num 51) cv_v) (cv$Pair (cv$Num 52) (cv$Num 0)) (cv$Pair (cv$Num 51) (cv$Num 0)))
                     (cv$Pair (cv$Num 50) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 46) cv_v)
                  (cv_if (cv_lt (cv$Num 47) cv_v)
                     (cv_if (cv_lt (cv$Num 48) cv_v) (cv$Pair (cv$Num 49) (cv$Num 0)) (cv$Pair (cv$Num 48) (cv$Num 0)))
                     (cv$Pair (cv$Num 47) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 44) cv_v)
                     (cv_if (cv_lt (cv$Num 45) cv_v) (cv$Pair (cv$Num 46) (cv$Num 0)) (cv$Pair (cv$Num 45) (cv$Num 0)))
                     (cv$Pair (cv$Num 44) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 36) cv_v)
               (cv_if (cv_lt (cv$Num 39) cv_v)
                  (cv_if (cv_lt (cv$Num 41) cv_v)
                     (cv_if (cv_lt (cv$Num 42) cv_v) (cv$Pair (cv$Num 43) (cv$Num 0)) (cv$Pair (cv$Num 42) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 40) cv_v) (cv$Pair (cv$Num 41) (cv$Num 0)) (cv$Pair (cv$Num 40) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 37) cv_v)
                     (cv_if (cv_lt (cv$Num 38) cv_v) (cv$Pair (cv$Num 39) (cv$Num 0)) (cv$Pair (cv$Num 38) (cv$Num 0)))
                     (cv$Pair (cv$Num 37) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 33) cv_v)
                  (cv_if (cv_lt (cv$Num 34) cv_v)
                     (cv_if (cv_lt (cv$Num 35) cv_v) (cv$Pair (cv$Num 36) (cv$Num 0)) (cv$Pair (cv$Num 35) (cv$Num 0)))
                     (cv$Pair (cv$Num 34) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 31) cv_v)
                     (cv_if (cv_lt (cv$Num 32) cv_v) (cv$Pair (cv$Num 33) (cv$Num 0)) (cv$Pair (cv$Num 32) (cv$Num 0)))
                     (cv$Pair (cv$Num 31) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 17) cv_v)
            (cv_if (cv_lt (cv$Num 23) cv_v)
               (cv_if (cv_lt (cv$Num 26) cv_v)
                  (cv_if (cv_lt (cv$Num 28) cv_v)
                     (cv_if (cv_lt (cv$Num 29) cv_v) (cv$Pair (cv$Num 30) (cv$Num 0)) (cv$Pair (cv$Num 29) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 27) cv_v) (cv$Pair (cv$Num 28) (cv$Num 0)) (cv$Pair (cv$Num 27) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 24) cv_v)
                     (cv_if (cv_lt (cv$Num 25) cv_v) (cv$Pair (cv$Num 26) (cv$Num 0)) (cv$Pair (cv$Num 25) (cv$Num 0)))
                     (cv$Pair (cv$Num 24) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 20) cv_v)
                  (cv_if (cv_lt (cv$Num 21) cv_v)
                     (cv_if (cv_lt (cv$Num 22) cv_v) (cv$Pair (cv$Num 23) (cv$Num 0)) (cv$Pair (cv$Num 22) (cv$Num 0)))
                     (cv$Pair (cv$Num 21) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 18) cv_v)
                     (cv_if (cv_lt (cv$Num 19) cv_v) (cv$Pair (cv$Num 20) (cv$Num 0)) (cv$Pair (cv$Num 19) (cv$Num 0)))
                     (cv$Pair (cv$Num 18) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 10) cv_v)
               (cv_if (cv_lt (cv$Num 13) cv_v)
                  (cv_if (cv_lt (cv$Num 15) cv_v)
                     (cv_if (cv_lt (cv$Num 16) cv_v) (cv$Pair (cv$Num 17) (cv$Num 0)) (cv$Pair (cv$Num 16) (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 14) cv_v) (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 14) (cv$Num 0))))
                  (cv_if (cv_lt (cv$Num 11) cv_v)
                     (cv_if (cv_lt (cv$Num 12) cv_v) (cv$Pair (cv$Num 13) (cv$Num 0)) (cv$Pair (cv$Num 12) (cv$Num 0)))
                     (cv$Pair (cv$Num 11) (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 6) cv_v)
                  (cv_if (cv_lt (cv$Num 8) cv_v)
                     (cv_if (cv_lt (cv$Num 9) cv_v) (cv$Pair (cv$Num 10) (cv$Num 0)) (cv$Pair (cv$Num 9) (cv$Num 0)))
                     (cv$Pair (cv$Num 8) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) cv_v)
                     (cv_if (cv_lt (cv$Num 5) cv_v) (cv$Pair (cv$Num 6) (cv$Num 0)) (cv$Pair (cv$Num 5) (cv$Num 0)))
                     (cv$Pair (cv$Num 4) (cv$Num 0))))))) -/
def cv_backend_enc_dec_ast_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 53) (cv_fst cv_v))
          (cv.Pair (cv.Num 56) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 53) (cv.Pair (cv_backend_enc_dec_ast_thunk_op_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv_backend_enc_dec_ast_test_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
          (cv.Pair (cv.Num 2) (cv.Pair (cv_backend_enc_dec_ast_test_enc' (cv_snd cv_v)) (cv.Num 0)))
          (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_ast_arith_enc' (cv_snd cv_v)) (cv.Num 0))))
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv_backend_enc_dec_ast_arith_enc' (cv_fst (cv_snd cv_v)))
            (cv.Pair (cv_backend_enc_dec_ast_prim_type_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 30) cv_v)
      (cv_if (cv_lt (cv.Num 43) cv_v)
        (cv_if (cv_lt (cv.Num 49) cv_v)
          (cv_if (cv_lt (cv.Num 52) cv_v)
            (cv_if (cv_lt (cv.Num 55) cv_v)
              (cv_if (cv_lt (cv.Num 57) cv_v) (cv.Pair (cv.Num 58) (cv.Num 0)) (cv.Pair (cv.Num 57) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 54) cv_v) (cv.Pair (cv.Num 55) (cv.Num 0)) (cv.Pair (cv.Num 54) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 50) cv_v)
              (cv_if (cv_lt (cv.Num 51) cv_v) (cv.Pair (cv.Num 52) (cv.Num 0)) (cv.Pair (cv.Num 51) (cv.Num 0)))
              (cv.Pair (cv.Num 50) (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 46) cv_v)
            (cv_if (cv_lt (cv.Num 47) cv_v)
              (cv_if (cv_lt (cv.Num 48) cv_v) (cv.Pair (cv.Num 49) (cv.Num 0)) (cv.Pair (cv.Num 48) (cv.Num 0)))
              (cv.Pair (cv.Num 47) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 44) cv_v)
              (cv_if (cv_lt (cv.Num 45) cv_v) (cv.Pair (cv.Num 46) (cv.Num 0)) (cv.Pair (cv.Num 45) (cv.Num 0)))
              (cv.Pair (cv.Num 44) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 36) cv_v)
          (cv_if (cv_lt (cv.Num 39) cv_v)
            (cv_if (cv_lt (cv.Num 41) cv_v)
              (cv_if (cv_lt (cv.Num 42) cv_v) (cv.Pair (cv.Num 43) (cv.Num 0)) (cv.Pair (cv.Num 42) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 40) cv_v) (cv.Pair (cv.Num 41) (cv.Num 0)) (cv.Pair (cv.Num 40) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 37) cv_v)
              (cv_if (cv_lt (cv.Num 38) cv_v) (cv.Pair (cv.Num 39) (cv.Num 0)) (cv.Pair (cv.Num 38) (cv.Num 0)))
              (cv.Pair (cv.Num 37) (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 33) cv_v)
            (cv_if (cv_lt (cv.Num 34) cv_v)
              (cv_if (cv_lt (cv.Num 35) cv_v) (cv.Pair (cv.Num 36) (cv.Num 0)) (cv.Pair (cv.Num 35) (cv.Num 0)))
              (cv.Pair (cv.Num 34) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 31) cv_v)
              (cv_if (cv_lt (cv.Num 32) cv_v) (cv.Pair (cv.Num 33) (cv.Num 0)) (cv.Pair (cv.Num 32) (cv.Num 0)))
              (cv.Pair (cv.Num 31) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 17) cv_v)
        (cv_if (cv_lt (cv.Num 23) cv_v)
          (cv_if (cv_lt (cv.Num 26) cv_v)
            (cv_if (cv_lt (cv.Num 28) cv_v)
              (cv_if (cv_lt (cv.Num 29) cv_v) (cv.Pair (cv.Num 30) (cv.Num 0)) (cv.Pair (cv.Num 29) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 27) cv_v) (cv.Pair (cv.Num 28) (cv.Num 0)) (cv.Pair (cv.Num 27) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 24) cv_v)
              (cv_if (cv_lt (cv.Num 25) cv_v) (cv.Pair (cv.Num 26) (cv.Num 0)) (cv.Pair (cv.Num 25) (cv.Num 0)))
              (cv.Pair (cv.Num 24) (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 20) cv_v)
            (cv_if (cv_lt (cv.Num 21) cv_v)
              (cv_if (cv_lt (cv.Num 22) cv_v) (cv.Pair (cv.Num 23) (cv.Num 0)) (cv.Pair (cv.Num 22) (cv.Num 0)))
              (cv.Pair (cv.Num 21) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 18) cv_v)
              (cv_if (cv_lt (cv.Num 19) cv_v) (cv.Pair (cv.Num 20) (cv.Num 0)) (cv.Pair (cv.Num 19) (cv.Num 0)))
              (cv.Pair (cv.Num 18) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 10) cv_v)
          (cv_if (cv_lt (cv.Num 13) cv_v)
            (cv_if (cv_lt (cv.Num 15) cv_v)
              (cv_if (cv_lt (cv.Num 16) cv_v) (cv.Pair (cv.Num 17) (cv.Num 0)) (cv.Pair (cv.Num 16) (cv.Num 0)))
              (cv_if (cv_lt (cv.Num 14) cv_v) (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 14) (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 11) cv_v)
              (cv_if (cv_lt (cv.Num 12) cv_v) (cv.Pair (cv.Num 13) (cv.Num 0)) (cv.Pair (cv.Num 12) (cv.Num 0)))
              (cv.Pair (cv.Num 11) (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 6) cv_v)
            (cv_if (cv_lt (cv.Num 8) cv_v)
              (cv_if (cv_lt (cv.Num 9) cv_v) (cv.Pair (cv.Num 10) (cv.Num 0)) (cv.Pair (cv.Num 9) (cv.Num 0)))
              (cv.Pair (cv.Num 8) (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) cv_v)
              (cv_if (cv_lt (cv.Num 5) cv_v) (cv.Pair (cv.Num 6) (cv.Num 0)) (cv.Pair (cv.Num 5) (cv.Num 0)))
              (cv.Pair (cv.Num 4) (cv.Num 0)))))))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_source_to_flat_glob_info_enc' cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv$Pair (cv$Num 2)
            (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
               (cv$Pair (cv_backend_enc_dec_ast_op_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_ast_lit_enc' (cv_snd cv_v)) (cv$Num 0))))
      (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_source_to_flat_glob_info_enc' (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv.Pair (cv.Num 2)
        (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd cv_v)))
          (cv.Pair (cv_backend_enc_dec_ast_op_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
      (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_ast_lit_enc' (cv_snd cv_v)) (cv.Num 0))))
    (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_source_to_flat_var_name_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
            (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd (cv_snd cv_v))) (cv$Num 0))))
      (cv_if (cv_ispair cv_v)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
               (cv$Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_backend_enc_dec_source_to_flat_glob_info_enc' (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))
         (cv$Num 0)) -/
def cv_backend_enc_dec_source_to_flat_var_name_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
        (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd (cv_snd cv_v))) (cv.Num 0))))
    (cv_if (cv_ispair cv_v)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv_backend_enc_dec_backend_common_tra_enc' (cv_fst (cv_snd cv_v)))
          (cv.Pair (cv_num_tree_enc_dec_num_enc' (cv_fst (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_backend_enc_dec_source_to_flat_glob_info_enc' (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))
      (cv.Num 0))

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_source_to_flat_var_name_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_source_to_flat_var_name_enc' cv_arg) -/
def cv_backend_enc_dec_source_to_flat_var_name_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_source_to_flat_var_name_enc' cv_arg)

/- HOL4: ∀cv_arg. cv_num_list_enc_dec_char_enc cv_arg = cv_num_list_enc_dec_num_enc cv_arg -/
def cv_num_list_enc_dec_char_enc (cv_arg : cv) : cv := cv_num_list_enc_dec_num_enc cv_arg

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_char_enc_ cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_char_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_char_enc_ (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_char_enc_ (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_char_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_char_enc_ (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_char_enc cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_char_enc_ cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_char_enc (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_char_enc_ cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v. cv_num_list_enc_dec_mlstring_enc cv_v = cv_if (cv_ispair cv_v) (cv_list_enc_char_enc (cv_snd cv_v)) (cv$Num 0) -/
def cv_num_list_enc_dec_mlstring_enc (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_list_enc_char_enc (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_mlstring_enc_source_t cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v))
            (cv_backend_enc_dec_source_to_flat_var_name_enc (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_prod_enc_mlstring_enc_source_t (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v))
        (cv_backend_enc_dec_source_to_flat_var_name_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__3 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_mlstring_enc_source_t (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__3 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__3 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_mlstring_enc_source_t (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__3 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_mlstring_enc_2 cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__3 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_mlstring_enc_2 (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__3 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: (∀cv_v.
     cv_namespace_enc'_1 cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv$Num 1)
          (cv$Pair (cv_list_enc_prod_enc_mlstring_enc_2 (cv_fst cv_v)) (cv_namespace_enc'_1_list (cv_snd cv_v))))
       (cv$Num 0)) ∧
  ∀cv_v.
    cv_namespace_enc'_1_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
                     (cv_num_list_enc_dec_mlstring_enc (cv_fst (cv_fst cv_v)))))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_namespace_enc'_1 (cv_snd (cv_fst cv_v))) (cv_namespace_enc'_1_list (cv_snd cv_v))))))
         (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
mutual
def cv_namespace_enc'_1 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_list_enc_prod_enc_mlstring_enc_2 (cv_fst cv_v)) (cv_namespace_enc'_1_list (cv_snd cv_v))))
    (cv.Num 0)
def cv_namespace_enc'_1_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
              (cv_num_list_enc_dec_mlstring_enc (cv_fst (cv_fst cv_v)))))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_namespace_enc'_1 (cv_snd (cv_fst cv_v))) (cv_namespace_enc'_1_list (cv_snd cv_v))))))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
end

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_list_enc_prod cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_list_enc_prod_enc_num_enc_num_ (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_list_enc_prod (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_list_enc_prod_enc_num_enc_num_ (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_option_enc_prod_enc_num_enc_li cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_prod_enc_num_enc_list_enc_prod (cv_snd cv_x_v)))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_option_enc_prod_enc_num_enc_li (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_prod_enc_num_enc_list_enc_prod (cv_snd cv_x_v))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_option_enc_pr cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_option_enc_prod_enc_num_enc_li (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_option_enc_pr (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_option_enc_prod_enc_num_enc_li (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_mlstring_enc_prod_enc_2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_option_enc_pr (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_mlstring_enc_prod_enc_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_option_enc_pr (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__4 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_mlstring_enc_prod_enc_2 (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__4 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__4 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_mlstring_enc_prod_enc_2 (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__4 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_mlstring_enc_3 cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__4 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_mlstring_enc_3 (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__4 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: (∀cv_v.
     cv_namespace_enc'_2 cv_v =
     cv_if (cv_ispair cv_v)
       (cv$Pair (cv$Num 1)
          (cv$Pair (cv_list_enc_prod_enc_mlstring_enc_3 (cv_fst cv_v)) (cv_namespace_enc'_2_list (cv_snd cv_v))))
       (cv$Num 0)) ∧
  ∀cv_v.
    cv_namespace_enc'_2_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
                     (cv_num_list_enc_dec_mlstring_enc (cv_fst (cv_fst cv_v)))))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_namespace_enc'_2 (cv_snd (cv_fst cv_v))) (cv_namespace_enc'_2_list (cv_snd cv_v))))))
         (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
mutual
def cv_namespace_enc'_2 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_list_enc_prod_enc_mlstring_enc_3 (cv_fst cv_v)) (cv_namespace_enc'_2_list (cv_snd cv_v))))
    (cv.Num 0)
def cv_namespace_enc'_2_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
              (cv_num_list_enc_dec_mlstring_enc (cv_fst (cv_fst cv_v)))))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_namespace_enc'_2 (cv_snd (cv_fst cv_v))) (cv_namespace_enc'_2_list (cv_snd cv_v))))))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
end

/- HOL4: (∀cv_v.
     cv_num_list_enc_dec_namespace_depth cv_v =
     cv_if (cv_ispair cv_v) (cv_add (cv$Num 1) (cv_num_list_enc_dec_namespace_depth_list (cv_snd cv_v))) (cv$Num 0)) ∧
  ∀cv_v.
    cv_num_list_enc_dec_namespace_depth_list cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_add (cv$Num 1)
            (cv_max (cv_num_list_enc_dec_namespace_depth (cv_snd (cv_fst cv_v)))
               (cv_num_list_enc_dec_namespace_depth_list (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0) -/
mutual
def cv_num_list_enc_dec_namespace_depth (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_add (cv.Num 1) (cv_num_list_enc_dec_namespace_depth_list (cv_snd cv_v))) (cv.Num 0)
def cv_num_list_enc_dec_namespace_depth_list (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_add (cv.Num 1)
        (cv_max (cv_num_list_enc_dec_namespace_depth (cv_snd (cv_fst cv_v)))
          (cv_num_list_enc_dec_namespace_depth_list (cv_snd cv_v))))
      (cv.Num 0))
    (cv.Num 0)
end

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_source_to_flat_environment_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv_num_list_enc_dec_num_enc
                  (cv_num_list_enc_dec_namespace_depth (cv_source_to_flat_recordtype.environment.seldef.c cv_x)))
               (cv_namespace_enc'_2 (cv_source_to_flat_recordtype.environment.seldef.c cv_x))))
         (cv$Pair (cv$Num 1)
            (cv$Pair
               (cv_num_list_enc_dec_num_enc
                  (cv_num_list_enc_dec_namespace_depth (cv_source_to_flat_recordtype.environment.seldef.v cv_x)))
               (cv_namespace_enc'_1 (cv_source_to_flat_recordtype.environment.seldef.v cv_x))))) -/
def cv_backend_enc_dec_source_to_flat_environment_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv_num_list_enc_dec_num_enc
            (cv_num_list_enc_dec_namespace_depth (to_data_cv.cv_source_to_flat_recordtype.environment.seldef.c cv_x)))
          (cv_namespace_enc'_2 (to_data_cv.cv_source_to_flat_recordtype.environment.seldef.c cv_x))))
      (cv.Pair (cv.Num 1)
        (cv.Pair
          (cv_num_list_enc_dec_num_enc
            (cv_num_list_enc_dec_namespace_depth (to_data_cv.cv_source_to_flat_recordtype.environment.seldef.v cv_x)))
          (cv_namespace_enc'_1 (to_data_cv.cv_source_to_flat_recordtype.environment.seldef.v cv_x)))))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_source_to_fla cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
            (cv_backend_enc_dec_source_to_flat_environment_enc (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_prod_enc_num_enc_source_to_fla (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
        (cv_backend_enc_dec_source_to_flat_environment_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__6 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_source_to_fla (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__6 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__6 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_source_to_fla (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__6 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_sour cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__6 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_sour (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__6 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_source_to_flat_enviro cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_source_to_flat_enviro (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv_backend_enc_dec_source_to_flat_environment_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                              (cv_spt_enc'_source_to_flat_enviro (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_source_to_flat_enviro (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_source_to_flat_enviro (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_backend_enc_dec_source_to_flat_environment_enc (cv_snd cv_x_v)))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_source_to_flat_enviro (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_source_to_flat_enviro (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair (cv_backend_enc_dec_source_to_flat_environment_enc (cv_fst (cv_snd (cv_snd cv_x_v))))
                    (cv_spt_enc'_source_to_flat_enviro (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_source_to_flat_enviro (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_source_to_flat_enviro (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_backend_enc_dec_source_to_flat_environment_enc (cv_snd cv_x_v)))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_sour cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_source_to_flat_enviro (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_sour (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_source_to_flat_enviro (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_source_to_flat_envir cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_sour (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_source_to_flat_envir (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_sour (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__4 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_source_to_flat_envir (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_sour (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__4 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_source_to_flat_envir (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_sour (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_sptree_wf cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_sptree_wf (cv_fst (cv_snd cv_v)))
               (cv_if (cv_sptree_wf (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv_sub (cv$Num 1)
                     (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0))
                        (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
            (cv_if (cv_sptree_wf (cv_fst (cv_snd cv_v)))
               (cv_if (cv_sptree_wf (cv_snd (cv_snd cv_v)))
                  (cv_sub (cv$Num 1)
                     (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv_eq (cv_snd (cv_snd cv_v)) (cv$Num 0))
                        (cv$Num 0))) (cv$Num 0)) (cv$Num 0))) (cv$Num 1)) (cv$Num 1) -/
def cv_sptree_wf (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_sptree_wf (cv_fst (cv_snd cv_v)))
          (cv_if (cv_sptree_wf (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_sub (cv.Num 1)
              (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0))
                (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0))
        (cv_if (cv_sptree_wf (cv_fst (cv_snd cv_v)))
          (cv_if (cv_sptree_wf (cv_snd (cv_snd cv_v)))
            (cv_sub (cv.Num 1)
              (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv_eq (cv_snd (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 1))
    (cv.Num 1)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_o_sum_enc_lis_2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
            (cv_sum_enc_list_enc_prod_enc_num__4
               (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_snd cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_snd cv_x_v)))))) (cv$Num 0) -/
def cv_prod_enc_num_enc_o_sum_enc_lis_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
        (cv_sum_enc_list_enc_prod_enc_num__4
          (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_snd cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_snd cv_x_v))))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__5 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_o_sum_enc_lis_2 (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__5 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__5 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_o_sum_enc_lis_2 (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__5 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_o_su_2 cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__5 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_o_su_2 (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__5 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_o_sum_enc_list_enc_pr_1 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv_sum_enc_list_enc_prod_enc_num__4
                                 (cv_if (cv_sptree_wf (cv_fst (cv_snd (cv_snd cv_x_v))))
                                    (cv$Pair (cv$Num 0) (cv_toAList (cv_fst (cv_snd (cv_snd cv_x_v)))))
                                    (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_x_v))))))
                              (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_sum_enc_list_enc_prod_enc_num__4
                  (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_snd cv_x_v)))
                     (cv$Pair (cv$Num 1) (cv_snd cv_x_v))))))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair
                    (cv_sum_enc_list_enc_prod_enc_num__4
                      (cv_if (cv_sptree_wf (cv_fst (cv_snd (cv_snd cv_x_v))))
                        (cv.Pair (cv.Num 0) (cv_toAList (cv_fst (cv_snd (cv_snd cv_x_v)))))
                        (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_x_v))))))
                    (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_sum_enc_list_enc_prod_enc_num__4
            (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_snd cv_x_v)))
              (cv.Pair (cv.Num 1) (cv_snd cv_x_v)))))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_o_su_2 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_o_su_2 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_o_sum_enc_list_enc_pr_1 (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_o_sum_enc_list_enc_p_2 cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_o_su_2 (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_o_sum_enc_list_enc_p_2 (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_o_su_2 (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__3 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_o_sum_enc_list_enc_p_2 (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_o_su_2 (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__3 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_o_sum_enc_list_enc_p_2 (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_o_su_2 (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_o_sum_enc_lis cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
            (cv_sum_enc_list_enc_prod_enc_num_
               (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_snd cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_snd cv_x_v)))))) (cv$Num 0) -/
def cv_prod_enc_num_enc_o_sum_enc_lis (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v))
        (cv_sum_enc_list_enc_prod_enc_num_
          (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_snd cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_snd cv_x_v))))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__2 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_o_sum_enc_lis (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__2 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__2 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_o_sum_enc_lis (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__2 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_o_su cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__2 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_o_su (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__2 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_spt_enc'_o_sum_enc_list_enc_pr cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd cv_x_v)))
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv_sum_enc_list_enc_prod_enc_num_
                                 (cv_if (cv_sptree_wf (cv_fst (cv_snd (cv_snd cv_x_v))))
                                    (cv$Pair (cv$Num 0) (cv_toAList (cv_fst (cv_snd (cv_snd cv_x_v)))))
                                    (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_x_v))))))
                              (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv$Num 0)))
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd cv_x_v)))
                        (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd cv_x_v))))))))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
               (cv_sum_enc_list_enc_prod_enc_num_
                  (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_snd cv_x_v)))
                     (cv$Pair (cv$Num 1) (cv_snd cv_x_v))))))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_spt_enc'_o_sum_enc_list_enc_pr (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd cv_x_v)))
                (cv.Pair (cv.Num 1)
                  (cv.Pair
                    (cv_sum_enc_list_enc_prod_enc_num_
                      (cv_if (cv_sptree_wf (cv_fst (cv_snd (cv_snd cv_x_v))))
                        (cv.Pair (cv.Num 0) (cv_toAList (cv_fst (cv_snd (cv_snd cv_x_v)))))
                        (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_x_v))))))
                    (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd (cv_snd cv_x_v))))))))))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv.Num 0)))
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_fst (cv_snd cv_x_v)))
                (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd (cv_snd cv_x_v))))))))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
          (cv_sum_enc_list_enc_prod_enc_num_
            (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_snd cv_x_v)))
              (cv.Pair (cv.Num 1) (cv_snd cv_x_v)))))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_spt_enc'_o_su cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_spt_enc'_o_su (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_spt_enc'_o_sum_enc_list_enc_pr (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_t.
    cv_spt_enc''_o_sum_enc_list_enc_p cv_x_t =
    cv_prod_enc_num_enc_spt_enc'_o_su (cv$Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t) -/
def cv_spt_enc''_o_sum_enc_list_enc_p (cv_x_t : cv) : cv :=
  cv_prod_enc_num_enc_spt_enc'_o_su (cv.Pair (cv_num_list_enc_dec_spt_depth cv_x_t) cv_x_t)

/- HOL4: ∀cv_x_v.
    cv_sum_enc_list_enc_prod_enc_num__2 cv_x_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_x_v))
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_spt_enc''_o_sum_enc_list_enc_p (cv_snd cv_x_v))))
      (cv_if (cv_ispair cv_x_v)
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
               (cv_list_enc_prod_enc_num_enc_o_su (cv_snd cv_x_v)))) (cv$Num 0)) -/
def cv_sum_enc_list_enc_prod_enc_num__2 (cv_x_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_x_v))
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_spt_enc''_o_sum_enc_list_enc_p (cv_snd cv_x_v))))
    (cv_if (cv_ispair cv_x_v)
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
          (cv_list_enc_prod_enc_num_enc_o_su (cv_snd cv_x_v))))
      (cv.Num 0))

/- HOL4: ∀cv_x_acc cv_x_i cv_x_v cv_y_v1 cv_y_v2 cv_y_v0 cv_y_v3 cv_y_v4.
    cv_split_at_pki_lam_lam___SND_lam cv_x_acc cv_x_i cv_x_v cv_y_v1 cv_y_v2 cv_y_v0 cv_y_v3 cv_y_v4 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_eq (cv_snd (cv_fst cv_x_v)) cv_y_v4)
         (let
            cv0 = cv$Pair (cv_fst cv_x_v) (cv_snd cv_x_v)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair (cv_APPEND (cv_REVERSE cv_x_acc) (cv_snd cv0))
                 (cv$Pair (cv$Pair (cv_fst cv0) (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v3)) cv_y_v1))
              (cv_if (cv_NULL cv_y_v3)
                 (cv$Pair cv_y_v0 (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v1)))
                 (let
                    cv1 = cv$Pair (cv_FRONT cv_y_v3) (cv_LAST cv_y_v3)
                  in
                    cv_if (cv_ispair cv1)
                      (cv_if (cv_ispair (cv_snd cv1))
                         (cv_if (cv_eq (cv_snd (cv_snd cv1)) cv_y_v4)
                            (cv$Pair cv_y_v0
                               (cv$Pair (cv_SNOC (cv$Pair (cv_fst (cv_snd cv1)) (cv$Num 0)) (cv_fst cv1))
                                  (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) (cv$Pair (cv$Pair (cv$Num 0) cv_y_v4) cv_y_v1))))
                            (cv$Pair cv_y_v0 (cv$Pair cv_y_v3 (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v1)))) (cv$Num 0))
                      (cv$Num 0))))
         (cv_split_at_pki_lam_lam___SND_lam (cv$Pair (cv_fst cv_x_v) cv_x_acc) (cv_add cv_x_i (cv$Num 1))
            (cv_snd cv_x_v) cv_y_v1 cv_y_v2 cv_y_v0 cv_y_v3 cv_y_v4))
      (let
         cv0 = cv$Num 0
       in
         cv_if (cv_ispair cv0)
           (cv$Pair (cv_APPEND (cv_REVERSE cv_x_acc) (cv_snd cv0))
              (cv$Pair (cv$Pair (cv_fst cv0) (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v3)) cv_y_v1))
           (cv_if (cv_NULL cv_y_v3) (cv$Pair cv_y_v0 (cv$Pair cv0 (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v1)))
              (let
                 cv1 = cv$Pair (cv_FRONT cv_y_v3) (cv_LAST cv_y_v3)
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv_if (cv_eq (cv_snd (cv_snd cv1)) cv_y_v4)
                         (cv$Pair cv_y_v0
                            (cv$Pair (cv_SNOC (cv$Pair (cv_fst (cv_snd cv1)) (cv$Num 0)) (cv_fst cv1))
                               (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) (cv$Pair (cv$Pair (cv$Num 0) cv_y_v4) cv_y_v1))))
                         (cv$Pair cv_y_v0 (cv$Pair cv_y_v3 (cv$Pair (cv$Pair cv_y_v4 cv_y_v2) cv_y_v1)))) (cv$Num 0))
                   (cv$Num 0)))) -/
def cv_split_at_pki_lam_lam___SND_lam (cv_x_acc : cv) (cv_x_i : cv) (cv_x_v : cv) (cv_y_v1 : cv) (cv_y_v2 : cv) (cv_y_v0 : cv) (cv_y_v3 : cv) (cv_y_v4 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_eq (cv_snd (cv_fst cv_x_v)) cv_y_v4)
      (let cv0 := cv.Pair (cv_fst cv_x_v) (cv_snd cv_x_v);
      cv_if (cv_ispair cv0)
        (cv.Pair (cv_APPEND (cv_REVERSE cv_x_acc) (cv_snd cv0))
          (cv.Pair (cv.Pair (cv_fst cv0) (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v3)) cv_y_v1))
        (cv_if (cv_NULL cv_y_v3) (cv.Pair cv_y_v0 (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v1)))
          (let cv1 := cv.Pair (cv_FRONT cv_y_v3) (cv_LAST cv_y_v3);
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_snd cv1))
              (cv_if (cv_eq (cv_snd (cv_snd cv1)) cv_y_v4)
                (cv.Pair cv_y_v0
                  (cv.Pair (cv_SNOC (cv.Pair (cv_fst (cv_snd cv1)) (cv.Num 0)) (cv_fst cv1))
                    (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) (cv.Pair (cv.Pair (cv.Num 0) cv_y_v4) cv_y_v1))))
                (cv.Pair cv_y_v0 (cv.Pair cv_y_v3 (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v1))))
              (cv.Num 0))
            (cv.Num 0))))
      (cv_split_at_pki_lam_lam___SND_lam (cv.Pair (cv_fst cv_x_v) cv_x_acc) (cv_add cv_x_i (cv.Num 1)) (cv_snd cv_x_v)
        cv_y_v1 cv_y_v2 cv_y_v0 cv_y_v3 cv_y_v4))
    (let cv0 := cv.Num 0;
    cv_if (cv_ispair cv0)
      (cv.Pair (cv_APPEND (cv_REVERSE cv_x_acc) (cv_snd cv0))
        (cv.Pair (cv.Pair (cv_fst cv0) (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v3)) cv_y_v1))
      (cv_if (cv_NULL cv_y_v3) (cv.Pair cv_y_v0 (cv.Pair cv0 (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v1)))
        (let cv1 := cv.Pair (cv_FRONT cv_y_v3) (cv_LAST cv_y_v3);
        cv_if (cv_ispair cv1)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv_if (cv_eq (cv_snd (cv_snd cv1)) cv_y_v4)
              (cv.Pair cv_y_v0
                (cv.Pair (cv_SNOC (cv.Pair (cv_fst (cv_snd cv1)) (cv.Num 0)) (cv_fst cv1))
                  (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) (cv.Pair (cv.Pair (cv.Num 0) cv_y_v4) cv_y_v1))))
              (cv.Pair cv_y_v0 (cv.Pair cv_y_v3 (cv.Pair (cv.Pair cv_y_v4 cv_y_v2) cv_y_v1))))
            (cv.Num 0))
          (cv.Num 0))))

/- HOL4: ∀cv_x_z cv_x_y cv_x_x cv_x_neg.
    cv_sort3_tail_lam_lam_pair_CASE_l cv_x_z cv_x_y cv_x_x cv_x_neg =
    cv_if
      (cv_sub (cv$Num 1)
         (cv_eq
            (cv_if (cv_ispair cv_x_x)
               (cv_if (cv_ispair (cv_snd cv_x_x))
                  (cv_if (cv_ispair cv_x_y)
                     (cv_if (cv_ispair (cv_snd cv_x_y))
                        (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))
                           (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y)))
                              (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_y))
                              (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y))))
                           (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) cv_x_neg))
      (cv_if
         (cv_sub (cv$Num 1)
            (cv_eq
               (cv_if (cv_ispair cv_x_y)
                  (cv_if (cv_ispair (cv_snd cv_x_y))
                     (cv_if (cv_ispair cv_x_z)
                        (cv_if (cv_ispair (cv_snd cv_x_z))
                           (cv_if (cv_eq (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))
                              (cv_if (cv_eq (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z)))
                                 (cv_lt (cv_fst cv_x_y) (cv_fst cv_x_z))
                                 (cv_lt (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z))))
                              (cv_lt (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))) (cv$Num 0)) (cv$Num 0))
                     (cv$Num 0)) (cv$Num 0)) cv_x_neg)) (cv$Pair cv_x_x (cv$Pair cv_x_y (cv$Pair cv_x_z (cv$Num 0))))
         (cv_if
            (cv_sub (cv$Num 1)
               (cv_eq
                  (cv_if (cv_ispair cv_x_x)
                     (cv_if (cv_ispair (cv_snd cv_x_x))
                        (cv_if (cv_ispair cv_x_z)
                           (cv_if (cv_ispair (cv_snd cv_x_z))
                              (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))
                                 (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z)))
                                    (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_z))
                                    (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z))))
                                 (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0)) cv_x_neg)) (cv$Pair cv_x_x (cv$Pair cv_x_z (cv$Pair cv_x_y (cv$Num 0))))
            (cv$Pair cv_x_z (cv$Pair cv_x_x (cv$Pair cv_x_y (cv$Num 0))))))
      (cv_if
         (cv_sub (cv$Num 1)
            (cv_eq
               (cv_if (cv_ispair cv_x_y)
                  (cv_if (cv_ispair (cv_snd cv_x_y))
                     (cv_if (cv_ispair cv_x_z)
                        (cv_if (cv_ispair (cv_snd cv_x_z))
                           (cv_if (cv_eq (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))
                              (cv_if (cv_eq (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z)))
                                 (cv_lt (cv_fst cv_x_y) (cv_fst cv_x_z))
                                 (cv_lt (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z))))
                              (cv_lt (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))) (cv$Num 0)) (cv$Num 0))
                     (cv$Num 0)) (cv$Num 0)) cv_x_neg))
         (cv_if
            (cv_sub (cv$Num 1)
               (cv_eq
                  (cv_if (cv_ispair cv_x_x)
                     (cv_if (cv_ispair (cv_snd cv_x_x))
                        (cv_if (cv_ispair cv_x_z)
                           (cv_if (cv_ispair (cv_snd cv_x_z))
                              (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))
                                 (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z)))
                                    (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_z))
                                    (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z))))
                                 (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))) (cv$Num 0)) (cv$Num 0))
                        (cv$Num 0)) (cv$Num 0)) cv_x_neg)) (cv$Pair cv_x_y (cv$Pair cv_x_x (cv$Pair cv_x_z (cv$Num 0))))
            (cv$Pair cv_x_y (cv$Pair cv_x_z (cv$Pair cv_x_x (cv$Num 0)))))
         (cv$Pair cv_x_z (cv$Pair cv_x_y (cv$Pair cv_x_x (cv$Num 0))))) -/
def cv_sort3_tail_lam_lam_pair_CASE_l (cv_x_z : cv) (cv_x_y : cv) (cv_x_x : cv) (cv_x_neg : cv) : cv :=
  cv_if
    (cv_sub (cv.Num 1)
      (cv_eq
        (cv_if (cv_ispair cv_x_x)
          (cv_if (cv_ispair (cv_snd cv_x_x))
            (cv_if (cv_ispair cv_x_y)
              (cv_if (cv_ispair (cv_snd cv_x_y))
                (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))
                  (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y)))
                    (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_y)) (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y))))
                  (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        cv_x_neg))
    (cv_if
      (cv_sub (cv.Num 1)
        (cv_eq
          (cv_if (cv_ispair cv_x_y)
            (cv_if (cv_ispair (cv_snd cv_x_y))
              (cv_if (cv_ispair cv_x_z)
                (cv_if (cv_ispair (cv_snd cv_x_z))
                  (cv_if (cv_eq (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))
                    (cv_if (cv_eq (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z)))
                      (cv_lt (cv_fst cv_x_y) (cv_fst cv_x_z)) (cv_lt (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z))))
                    (cv_lt (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          cv_x_neg))
      (cv.Pair cv_x_x (cv.Pair cv_x_y (cv.Pair cv_x_z (cv.Num 0))))
      (cv_if
        (cv_sub (cv.Num 1)
          (cv_eq
            (cv_if (cv_ispair cv_x_x)
              (cv_if (cv_ispair (cv_snd cv_x_x))
                (cv_if (cv_ispair cv_x_z)
                  (cv_if (cv_ispair (cv_snd cv_x_z))
                    (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))
                      (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z)))
                        (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_z))
                        (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z))))
                      (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            cv_x_neg))
        (cv.Pair cv_x_x (cv.Pair cv_x_z (cv.Pair cv_x_y (cv.Num 0))))
        (cv.Pair cv_x_z (cv.Pair cv_x_x (cv.Pair cv_x_y (cv.Num 0))))))
    (cv_if
      (cv_sub (cv.Num 1)
        (cv_eq
          (cv_if (cv_ispair cv_x_y)
            (cv_if (cv_ispair (cv_snd cv_x_y))
              (cv_if (cv_ispair cv_x_z)
                (cv_if (cv_ispair (cv_snd cv_x_z))
                  (cv_if (cv_eq (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z)))
                    (cv_if (cv_eq (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z)))
                      (cv_lt (cv_fst cv_x_y) (cv_fst cv_x_z)) (cv_lt (cv_snd (cv_snd cv_x_y)) (cv_snd (cv_snd cv_x_z))))
                    (cv_lt (cv_fst (cv_snd cv_x_y)) (cv_fst (cv_snd cv_x_z))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          cv_x_neg))
      (cv_if
        (cv_sub (cv.Num 1)
          (cv_eq
            (cv_if (cv_ispair cv_x_x)
              (cv_if (cv_ispair (cv_snd cv_x_x))
                (cv_if (cv_ispair cv_x_z)
                  (cv_if (cv_ispair (cv_snd cv_x_z))
                    (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z)))
                      (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z)))
                        (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_z))
                        (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_z))))
                      (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_z))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            cv_x_neg))
        (cv.Pair cv_x_y (cv.Pair cv_x_x (cv.Pair cv_x_z (cv.Num 0))))
        (cv.Pair cv_x_y (cv.Pair cv_x_z (cv.Pair cv_x_x (cv.Num 0)))))
      (cv.Pair cv_x_z (cv.Pair cv_x_y (cv.Pair cv_x_x (cv.Num 0)))))

/- HOL4: ∀cv_x_y cv_x_x cv_x_neg.
    cv_sort2_tail_lam_lam_pair_CASE_l cv_x_y cv_x_x cv_x_neg =
    cv_if
      (cv_sub (cv$Num 1)
         (cv_eq
            (cv_if (cv_ispair cv_x_x)
               (cv_if (cv_ispair (cv_snd cv_x_x))
                  (cv_if (cv_ispair cv_x_y)
                     (cv_if (cv_ispair (cv_snd cv_x_y))
                        (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))
                           (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y)))
                              (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_y))
                              (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y))))
                           (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
               (cv$Num 0)) cv_x_neg)) (cv$Pair cv_x_x (cv$Pair cv_x_y (cv$Num 0)))
      (cv$Pair cv_x_y (cv$Pair cv_x_x (cv$Num 0))) -/
def cv_sort2_tail_lam_lam_pair_CASE_l (cv_x_y : cv) (cv_x_x : cv) (cv_x_neg : cv) : cv :=
  cv_if
    (cv_sub (cv.Num 1)
      (cv_eq
        (cv_if (cv_ispair cv_x_x)
          (cv_if (cv_ispair (cv_snd cv_x_x))
            (cv_if (cv_ispair cv_x_y)
              (cv_if (cv_ispair (cv_snd cv_x_y))
                (cv_if (cv_eq (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y)))
                  (cv_if (cv_eq (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y)))
                    (cv_lt (cv_fst cv_x_x) (cv_fst cv_x_y)) (cv_lt (cv_snd (cv_snd cv_x_x)) (cv_snd (cv_snd cv_x_y))))
                  (cv_lt (cv_fst (cv_snd cv_x_x)) (cv_fst (cv_snd cv_x_y))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        cv_x_neg))
    (cv.Pair cv_x_x (cv.Pair cv_x_y (cv.Num 0))) (cv.Pair cv_x_y (cv.Pair cv_x_x (cv.Num 0)))

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_closLang_exp_enc cv_arg = cv_num_tree_enc_dec_num_tree_enc (cv_closLang_exp_enc_aux cv_arg) -/
def cv_backend_enc_dec_closLang_exp_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_closLang_exp_enc_aux cv_arg)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_closLang_exp_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_closLang_exp_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_closLang_exp_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_backend_enc_dec_closLang_exp_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_num_enc_prod_enc_num__3 cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_closLang_exp_ (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_num_enc_prod_enc_num__3 (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_num_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_closLang_exp_ (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__9 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_num_enc_prod_enc_num__3 (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__9 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__9 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_num_enc_prod_enc_num__3 (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__9 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_num_enc_prod_3 cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__9 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_num_enc_prod_3 (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__9 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_prod_enc_o_sum_enc_list_enc_pr cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair
            (cv_sum_enc_list_enc_prod_enc_num__7
               (cv_if (cv_sptree_wf (cv_fst cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_fst cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_fst cv_x_v)))) (cv_list_enc_prod_enc_num_enc_prod_3 (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_o_sum_enc_list_enc_pr (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair
        (cv_sum_enc_list_enc_prod_enc_num__7
          (cv_if (cv_sptree_wf (cv_fst cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_fst cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_fst cv_x_v))))
        (cv_list_enc_prod_enc_num_enc_prod_3 (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_prod_enc_mlstring_enc_prod_enc cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_num_enc (cv_snd cv_x_v))))
      (cv$Num 0) -/
def cv_prod_enc_mlstring_enc_prod_enc (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v)) (cv_prod_enc_num_enc_num_enc (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_option_enc_o_sum_enc_list_enc_ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_sum_enc_list_enc_prod_enc_num_
               (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv$Pair (cv$Num 0) (cv_toAList (cv_snd cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_snd cv_x_v)))))) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_option_enc_o_sum_enc_list_enc_ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_sum_enc_list_enc_prod_enc_num_
          (cv_if (cv_sptree_wf (cv_snd cv_x_v)) (cv.Pair (cv.Num 0) (cv_toAList (cv_snd cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_snd cv_x_v))))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ffi_shmem_op_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 1) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Num 0)) -/
def cv_backend_enc_dec_ffi_shmem_op_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 1) (cv.Num 0)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_backend_enc_dec_ffi_ffiname_enc' cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 1) (cv$Pair (cv_backend_enc_dec_ffi_shmem_op_enc' (cv_snd cv_v)) (cv$Num 0)))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv$Num 0)))
         (cv$Num 0)) -/
def cv_backend_enc_dec_ffi_ffiname_enc' (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv.Pair (cv.Num 1) (cv.Pair (cv_backend_enc_dec_ffi_shmem_op_enc' (cv_snd cv_v)) (cv.Num 0)))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_backend_enc_dec_mlstring_enc' (cv_snd cv_v)) (cv.Num 0)))
      (cv.Num 0))

/- HOL4: ∀cv_arg.
    cv_backend_enc_dec_ffi_ffiname_enc cv_arg =
    cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_ffi_ffiname_enc' cv_arg) -/
def cv_backend_enc_dec_ffi_ffiname_enc (cv_arg : cv) : cv :=
  cv_num_tree_enc_dec_num_tree_enc (cv_backend_enc_dec_ffi_ffiname_enc' cv_arg)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_ffi_ffina cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_backend_enc_dec_ffi_ffiname_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_ffi_ffina (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_ffi_ffina (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_backend_enc_dec_ffi_ffiname_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_ffi_ffina (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_ffi_ffiname_enc cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_ffi_ffina cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_ffi_ffiname_enc (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_ffi_ffina cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v.
    cv_option_enc_list_enc_ffi_ffinam cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0))) (cv_list_enc_ffi_ffiname_enc (cv_snd cv_x_v))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_option_enc_list_enc_ffi_ffinam (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))) (cv_list_enc_ffi_ffiname_enc (cv_snd cv_x_v))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_clos_known_recordtype.config.seldef.initial_inline_factor cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_clos_known_recordtype.config.seldef.initial_inline_factor (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_clos_known_recordtype.config.seldef.val_approx_spt cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_clos_known_recordtype.config.seldef.val_approx_spt (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_clos_known_config_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_clos_known_recordtype.config.seldef.inline_max_body_size cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_num_enc (cv_clos_known_recordtype.config.seldef.inline_factor cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv_num_list_enc_dec_num_enc (cv_clos_known_recordtype.config.seldef.initial_inline_factor cv_x))
                     (cv_sum_enc_list_enc_prod_enc_num__8
                        (cv_if (cv_sptree_wf (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x))
                           (cv$Pair (cv$Num 0) (cv_toAList (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x)))
                           (cv$Pair (cv$Num 1) (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x))))))))) -/
def cv_backend_enc_dec_clos_known_config_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_known_recordtype.config.seldef.inline_max_body_size cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_num_enc (to_data_cv.cv_clos_known_recordtype.config.seldef.inline_factor cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_num_list_enc_dec_num_enc (cv_clos_known_recordtype.config.seldef.initial_inline_factor cv_x))
              (cv_sum_enc_list_enc_prod_enc_num__8
                (cv_if (cv_sptree_wf (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x))
                  (cv.Pair (cv.Num 0) (cv_toAList (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x)))
                  (cv.Pair (cv.Num 1) (cv_clos_known_recordtype.config.seldef.val_approx_spt cv_x)))))))))

/- HOL4: ∀cv_x_v.
    cv_option_enc_clos_known_config_e cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))
            (cv_backend_enc_dec_clos_known_config_enc (cv_snd cv_x_v))))
      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_option_enc_clos_known_config_e (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0)))
        (cv_backend_enc_dec_clos_known_config_enc (cv_snd cv_x_v))))
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: from_num_tree_enc_dec_num_tree_enc_dec_num_tree (Tree v0 v1) =
  cv$Pair (cv$Num v0) (from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree v1) -/
def from_num_tree_enc_dec_num_tree_enc_dec_num_tree : num_tree → cv
  | num_tree.Tree v0 v1 =>
    cv.Pair (cv.Num v0) (from_list from_num_tree_enc_dec_num_tree_enc_dec_num_tree v1)

/- HOL4: ∀cv_v0 cv_v.
    cv_word_alloc_heu_max cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                     (cv_if (cv_ispair (cv_snd cv0))
                        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                 (cv$Pair (cv_max (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                                    (cv$Pair (cv_max (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                                       (cv$Pair
                                          (cv_max (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv$Pair
                                             (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                             (cv_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))) (cv$Num 0))
                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_word_alloc_heu_max (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd (cv_fst cv0)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv0))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
            (cv_if (cv_ispair (cv_snd cv0))
              (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv.Pair (cv_max (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                      (cv.Pair (cv_max (cv_fst (cv_snd (cv_fst cv0))) (cv_fst (cv_snd (cv_snd cv0))))
                        (cv.Pair
                          (cv_max (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Pair
                            (cv_max (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                            (cv_max (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_y_y_t1 cv_x_v cv_x_i.
    cv_mapi0_lam_lam_LET_lam_option_C cv_x_v cv_x_i cv_y_y_t1 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_x_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_x_v))
            (let
               cv0 = cv_lrnext cv_x_i
             in
               cv_mk_BS
                 (cv_mapi0_lam_lam_LET_lam_option_C (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv$Num 2) cv0))
                    cv_y_y_t1)
                 (let
                    cv1 = cv_lookup cv_x_i cv_y_y_t1
                  in
                    cv_if (cv_ispair cv1) (cv_word_alloc_heu_max (cv_fst (cv_snd (cv_snd cv_x_v))) (cv_snd cv1))
                      (cv_fst (cv_snd (cv_snd cv_x_v))))
                 (cv_mapi0_lam_lam_LET_lam_option_C (cv_snd (cv_snd (cv_snd cv_x_v))) (cv_add cv_x_i cv0) cv_y_y_t1))
            (let
               cv0 = cv_lrnext cv_x_i
             in
               cv_mk_BN
                 (cv_mapi0_lam_lam_LET_lam_option_C (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv$Num 2) cv0))
                    cv_y_y_t1)
                 (cv_mapi0_lam_lam_LET_lam_option_C (cv_snd (cv_snd cv_x_v)) (cv_add cv_x_i cv0) cv_y_y_t1)))
         (cv$Pair (cv$Num 1)
            (let
               cv0 = cv_lookup cv_x_i cv_y_y_t1
             in
               cv_if (cv_ispair cv0) (cv_word_alloc_heu_max (cv_snd cv_x_v) (cv_snd cv0)) (cv_snd cv_x_v)))) (cv$Num 0) -/
def cv_mapi0_lam_lam_LET_lam_option_C (cv_x_v : cv) (cv_x_i : cv) (cv_y_y_t1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_x_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_x_v))
        (let cv0 := cv_lrnext cv_x_i;
        cv_mk_BS
          (cv_mapi0_lam_lam_LET_lam_option_C (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv.Num 2) cv0)) cv_y_y_t1)
          (let cv1 := cv_lookup cv_x_i cv_y_y_t1;
          cv_if (cv_ispair cv1) (cv_word_alloc_heu_max (cv_fst (cv_snd (cv_snd cv_x_v))) (cv_snd cv1))
            (cv_fst (cv_snd (cv_snd cv_x_v))))
          (cv_mapi0_lam_lam_LET_lam_option_C (cv_snd (cv_snd (cv_snd cv_x_v))) (cv_add cv_x_i cv0) cv_y_y_t1))
        (let cv0 := cv_lrnext cv_x_i;
        cv_mk_BN
          (cv_mapi0_lam_lam_LET_lam_option_C (cv_fst (cv_snd cv_x_v)) (cv_add cv_x_i (cv_mul (cv.Num 2) cv0)) cv_y_y_t1)
          (cv_mapi0_lam_lam_LET_lam_option_C (cv_snd (cv_snd cv_x_v)) (cv_add cv_x_i cv0) cv_y_y_t1)))
      (cv.Pair (cv.Num 1)
        (let cv0 := cv_lookup cv_x_i cv_y_y_t1;
        cv_if (cv_ispair cv0) (cv_word_alloc_heu_max (cv_snd cv_x_v) (cv_snd cv0)) (cv_snd cv_x_v))))
    (cv.Num 0)

/- HOL4: ∀cv_x_pt cv_y_t1.
    cv_mapi_lam_lam_LET_lam_option_CA cv_x_pt cv_y_t1 = cv_mapi0_lam_lam_LET_lam_option_C cv_x_pt (cv$Num 0) cv_y_t1 -/
def cv_mapi_lam_lam_LET_lam_option_CA (cv_x_pt : cv) (cv_y_t1 : cv) : cv :=
  cv_mapi0_lam_lam_LET_lam_option_C cv_x_pt (cv.Num 0) cv_y_t1

/- HOL4: ∀cv_n. cv_reg_alloc_is_phy_var cv_n = cv_eq (cv_mod cv_n (cv$Num 2)) (cv$Num 0) -/
def cv_reg_alloc_is_phy_var (cv_n : cv) : cv := cv_eq (cv_mod cv_n (cv.Num 2)) (cv.Num 0)

/- HOL4: ∀cv_col cv_x.
    cv_word_alloc_total_colour cv_col cv_x =
    (let
       cv0 = cv_lookup cv_x cv_col
     in
       cv_if (cv_ispair cv0) (cv_mul (cv$Num 2) (cv_snd cv0)) (cv_if (cv_reg_alloc_is_phy_var cv_x) cv_x (cv$Num 0))) -/
def cv_word_alloc_total_colour (cv_col : cv) (cv_x : cv) : cv :=
  let cv0 := cv_lookup cv_x cv_col;
  cv_if (cv_ispair cv0) (cv_mul (cv.Num 2) (cv_snd cv0)) (cv_if (cv_reg_alloc_is_phy_var cv_x) cv_x (cv.Num 0))

/- HOL4: ∀cv_y_colour cv_x_v.
    cv_MAP_total_colour cv_x_v cv_y_colour =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst cv_x_v))
         (cv_MAP_total_colour (cv_snd cv_x_v) cv_y_colour)) (cv$Num 0) -/
def cv_MAP_total_colour (cv_x_v : cv) (cv_y_colour : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst cv_x_v)) (cv_MAP_total_colour (cv_snd cv_x_v) cv_y_colour))
    (cv.Num 0)

/- HOL4: ∀cv_y_colour cv_x_v.
    cv_MAP_o_total_colour_FST_toAList cv_x_v cv_y_colour =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst (cv_fst cv_x_v)))
         (cv_MAP_o_total_colour_FST_toAList (cv_snd cv_x_v) cv_y_colour)) (cv$Num 0) -/
def cv_MAP_o_total_colour_FST_toAList (cv_x_v : cv) (cv_y_colour : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst (cv_fst cv_x_v)))
      (cv_MAP_o_total_colour_FST_toAList (cv_snd cv_x_v) cv_y_colour))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_copy_recordtype.copy_state.seldef.from_eq cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_word_copy_recordtype.copy_state.seldef.from_eq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_copy_recordtype.copy_state.seldef.to_eq cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_word_copy_recordtype.copy_state.seldef.to_eq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_cs cv_v.
    cv_word_copy_lookup_eq cv_cs cv_v =
    (let
       cv0 = cv_lookup cv_v (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)
          in
            cv_if (cv_ispair cv1) (cv_snd cv1) cv_v) cv_v) -/
def cv_word_copy_lookup_eq (cv_cs : cv) (cv_v : cv) : cv :=
  let cv0 := cv_lookup cv_v (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs);
  cv_if (cv_ispair cv0)
    (let cv1 := cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs);
    cv_if (cv_ispair cv1) (cv_snd cv1) cv_v)
    cv_v

/- HOL4: ∀cv_y_cs cv_x_v.
    cv_MAP_lookup_eq cv_x_v cv_y_cs =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_copy_lookup_eq cv_y_cs (cv_fst cv_x_v)) (cv_MAP_lookup_eq (cv_snd cv_x_v) cv_y_cs)) (cv$Num 0) -/
def cv_MAP_lookup_eq (cv_x_v : cv) (cv_y_cs : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_copy_lookup_eq cv_y_cs (cv_fst cv_x_v)) (cv_MAP_lookup_eq (cv_snd cv_x_v) cv_y_cs)) (cv.Num 0)

/- HOL4: ∀v0 v1 v2 v3.
    from_word_copy_word_copy_copy_state (copy_state v0 v1 v2 v3) =
    cv$Pair (from_sptree_sptree_spt cv$Num v0)
      (cv$Pair (from_sptree_sptree_spt cv$Num v1)
         (cv$Pair (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) v2) (cv$Num v3))) -/
def from_word_copy_word_copy_copy_state (s : word_copy.copy_state) : cv :=
  cv.Pair (from_sptree_sptree_spt cv.Num s.to_eq)
    (cv.Pair (from_sptree_sptree_spt cv.Num s.from_eq)
      (cv.Pair (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) s.store_to_eq) (cv.Num s.next)))

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_pair' cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
               (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_snd (cv_snd (cv_fst cv_x_v))) (cv_fst (cv_snd (cv_fst cv_x_v)))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_snd (cv_snd (cv_fst cv_x_v)))))
                  (cv$Pair (cv_fst (cv_fst cv_x_v))
                     (cv$Pair (cv_snd (cv_snd (cv_fst cv_x_v))) (cv_fst (cv_snd (cv_fst cv_x_v)))))) (cv$Num 0))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair' (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair' (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_snd (cv_snd (cv_fst cv_x_v))) (cv_fst (cv_snd (cv_fst cv_x_v)))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_fst (cv_snd (cv_fst cv_x_v))) (cv_snd (cv_snd (cv_fst cv_x_v)))))
            (cv.Pair (cv_fst (cv_fst cv_x_v))
              (cv.Pair (cv_snd (cv_snd (cv_fst cv_x_v))) (cv_fst (cv_snd (cv_fst cv_x_v))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair' (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_y_l1 cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam_LET_ cv_x_v cv_y_l1 =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (let
               cv0 = cv_ALOOKUP cv_y_l1 (cv_snd (cv_fst cv_x_v))
             in
               cv_if (cv_ispair cv0) (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv_snd cv0))
                 (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam_LET_ (cv_snd cv_x_v) cv_y_l1)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_LET_ (cv_x_v : cv) (cv_y_l1 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (let cv0 := cv_ALOOKUP cv_y_l1 (cv_snd (cv_fst cv_x_v));
        cv_if (cv_ispair cv0) (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv_snd cv0))
          (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv_snd (cv_fst cv_x_v))))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_LET_ (cv_snd cv_x_v) cv_y_l1))
    (cv.Num 0)

/- HOL4: ∀cv_y_colour cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___to cv_x_v cv_y_colour =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst (cv_fst cv_x_v))) (cv_snd (cv_fst cv_x_v)))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam___to (cv_snd cv_x_v) cv_y_colour)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___to (cv_x_v : cv) (cv_y_colour : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv_word_alloc_total_colour cv_y_colour (cv_fst (cv_fst cv_x_v))) (cv_snd (cv_fst cv_x_v))) (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___to (cv_snd cv_x_v) cv_y_colour))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___SO cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv$Pair (cv$Num 1) (cv_fst (cv_fst cv_x_v))) (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_x_v))))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam___SO (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___SO (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv.Pair (cv.Num 1) (cv_fst (cv_fst cv_x_v))) (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_x_v))))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___SO (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam__ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv$Pair (cv_snd (cv_fst cv_x_v)) (cv_fst (cv_fst cv_x_v))) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam__ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_if (cv_ispair (cv_fst cv_x_v)) (cv.Pair (cv_snd (cv_fst cv_x_v)) (cv_fst (cv_fst cv_x_v))) (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_word_cse_recordtype.knowledge.seldef.to_canonical (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_data cv_r.
    cv_word_cse_canonicalRegs cv_data cv_r =
    cv_misc_lookup_any cv_r (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_r -/
def cv_word_cse_canonicalRegs (cv_data : cv) (cv_r : cv) : cv :=
  cv_misc_lookup_any cv_r (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_r

/- HOL4: ∀cv_y_v cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___ca cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv_word_cse_canonicalRegs cv_y_v (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
         (cv_MAP_lam_pair_CASE_lam_lam___ca (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___ca (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv_word_cse_canonicalRegs cv_y_v (cv_snd (cv_fst cv_x_v)))) (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___ca (cv_snd cv_x_v) cv_y_v))
    (cv.Num 0)

/- HOL4: (∀f0 f1. from_balanced_map_balanced_map_balanced_map f0 f1 Tip = cv$Num 0) ∧
  ∀f0 f1 v0 v1 v2 v3 v4.
    from_balanced_map_balanced_map_balanced_map f0 f1 (Bin v0 v1 v2 v3 v4) =
    cv$Pair (cv$Num v0)
      (cv$Pair (f0 v1)
         (cv$Pair (f1 v2)
            (cv$Pair (from_balanced_map_balanced_map_balanced_map f0 f1 v3)
               (from_balanced_map_balanced_map_balanced_map f0 f1 v4)))) -/
def from_balanced_map_balanced_map_balanced_map {κ v : Type} : (κ → cv) → (v → cv) → balanced_map κ v → cv
  | f0, f1, Tip => cv.Num 0
  | f0, f1, Bin v0 v1 v2 v3 v4 =>
    cv.Pair (cv.Num v0)
      (cv.Pair (f0 v1)
        (cv.Pair (f1 v2)
          (cv.Pair (from_balanced_map_balanced_map_balanced_map f0 f1 v3)
            (from_balanced_map_balanced_map_balanced_map f0 f1 v4))))

/- HOL4: ∀v0 v1 v2 v3 v4.
    from_word_cse_word_cse_knowledge (knowledge v0 v1 v2 v3 v4) =
    cv$Pair (from_sptree_sptree_spt cv$Num v0)
      (cv$Pair (from_sptree_sptree_spt cv$Num v1)
         (cv$Pair (from_list (from_pair from_stackLang_stackLang_store_name cv$Num) v2)
            (cv$Pair (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) cv$Num v3)
               (from_balanced_map_balanced_map_balanced_map (from_list cv$Num) cv$Num v4)))) -/
def from_word_cse_word_cse_knowledge (k : word_cse.knowledge) : cv :=
  cv.Pair (from_sptree_sptree_spt cv.Num k.to_canonical)
    (cv.Pair (from_sptree_sptree_spt cv.Num k.to_latest)
      (cv.Pair (from_list (from_pair from_stackLang_stackLang_store_name cv.Num) k.gets_mem)
        (cv.Pair (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) cv.Num k.instrs_mem)
          (from_balanced_map_balanced_map_balanced_map (from_list cv.Num) cv.Num k.loads_mem))))

/- HOL4: ∀cv_n. cv_data_to_word_adjust_var cv_n = cv_add (cv_mul (cv$Num 2) cv_n) (cv$Num 2) -/
def cv_data_to_word_adjust_var (cv_n : cv) : cv := cv_add (cv_mul (cv.Num 2) cv_n) (cv.Num 2)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_pair_CASE_lam_lam___ad cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v)) (cv$Pair (cv_data_to_word_adjust_var (cv_fst (cv_fst cv_x_v))) (cv$Num 0))
            (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam___ad (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam___ad (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v)) (cv.Pair (cv_data_to_word_adjust_var (cv_fst (cv_fst cv_x_v))) (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam___ad (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam_implode_APPEND_CONS_CH cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Pair (cv$Num 0) (cv_APPEND (cv_fst cv_x_v) (cv$Pair (cv$Num 10) (cv$Num 0))))
         (cv_MAP_lam_implode_APPEND_CONS_CH (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_implode_APPEND_CONS_CH (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Pair (cv.Num 0) (cv_APPEND (cv_fst cv_x_v) (cv.Pair (cv.Num 10) (cv.Num 0))))
      (cv_MAP_lam_implode_APPEND_CONS_CH (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_MAP_lam___one cv_x_v =
    cv_if (cv_ispair cv_x_v) (cv$Pair (cv$Pair (cv_fst cv_x_v) (cv$Num 0)) (cv_MAP_lam___one (cv_snd cv_x_v)))
      (cv$Num 0) -/
def cv_MAP_lam___one (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv.Pair (cv.Pair (cv_fst cv_x_v) (cv.Num 0)) (cv_MAP_lam___one (cv_snd cv_x_v))) (cv.Num 0)

/- HOL4: ∀cv_y_data cv_x_v.
    cv_MAP_canonicalRegs cv_x_v cv_y_data =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv_word_cse_canonicalRegs cv_y_data (cv_fst cv_x_v)) (cv_MAP_canonicalRegs (cv_snd cv_x_v) cv_y_data))
      (cv$Num 0) -/
def cv_MAP_canonicalRegs (cv_x_v : cv) (cv_y_data : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv_word_cse_canonicalRegs cv_y_data (cv_fst cv_x_v)) (cv_MAP_canonicalRegs (cv_snd cv_x_v) cv_y_data))
    (cv.Num 0)

/- HOL4: ∀cv_y_stamp cv_x_v cv_x_i.
    cv_list_mapi_0_lam_lam_pair_CASE_' cv_x_v cv_y_stamp cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv$Pair (cv_fst (cv_fst cv_x_v))
               (cv$Pair (cv_LENGTH (cv_snd (cv_fst cv_x_v)))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_fst cv_x_v)) (cv$Pair cv_y_stamp cv_x_i))))) (cv$Num 0))
         (cv_list_mapi_0_lam_lam_pair_CASE_' (cv_snd cv_x_v) cv_y_stamp (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_list_mapi_0_lam_lam_pair_CASE_' (cv_x_v : cv) (cv_y_stamp : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv.Pair (cv_fst (cv_fst cv_x_v))
          (cv.Pair (cv_LENGTH (cv_snd (cv_fst cv_x_v)))
            (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_fst cv_x_v)) (cv.Pair cv_y_stamp cv_x_i)))))
        (cv.Num 0))
      (cv_list_mapi_0_lam_lam_pair_CASE_' (cv_snd cv_x_v) cv_y_stamp (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: (∀v0 v1 v2.
     from_semanticPrimitives_semanticPrimitives_stamp (TypeStamp v0 v1 v2) =
     cv$Pair (cv$Num 0) (cv$Pair (from_mlstring_mlstring_mlstring v0) (cv$Pair (cv$Num v1) (cv$Num v2)))) ∧
  ∀v0. from_semanticPrimitives_semanticPrimitives_stamp (ExnStamp v0) = cv$Pair (cv$Num 1) (cv$Num v0) -/
def from_semanticPrimitives_semanticPrimitives_stamp : stamp → cv
  | TypeStamp v0 v1 v2 =>
    cv.Pair (cv.Num 0) (cv.Pair (from_mlstring_mlstring_mlstring v0) (cv.Pair (cv.Num v1) (cv.Num v2)))
  | ExnStamp v0 => cv.Pair (cv.Num 1) (cv.Num v0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_prod_enc__1 cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_prod_enc_mlstring_enc_prod_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_prod_enc__1 (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_prod_enc__1 (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_prod_enc_mlstring_enc_prod_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_prod_enc__1 (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_prod_enc_mlstring_enc cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_prod_enc__1 cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_prod_enc_mlstring_enc (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_prod_enc__1 cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_option_en cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_option_enc_o_sum_enc_list_enc_ (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_option_en (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_option_en (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_option_enc_o_sum_enc_list_enc_ (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_option_en (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_option_enc_o_sum_enc_ cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_option_en cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_option_enc_o_sum_enc_ (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_option_en cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_mlstring_ cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_mlstring_ (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_mlstring_ (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_num_list_enc_dec_mlstring_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_mlstring_ (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_mlstring_enc_recordty cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_mlstring_ cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_mlstring_enc_recordty (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_mlstring_ cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_lab_to_target_recordtype.shmem_info_num.seldef.reg cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) -/
def cv_lab_to_target_recordtype.shmem_info_num.seldef.reg (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)

/- HOL4: ∀cv_arg.
    cv_num_list_enc_dec_int_enc cv_arg =
    cv_num_list_enc_dec_num_enc
      (cv_if (cv_int_lt cv_arg (cv$Num 0)) (cv_add (cv_mul (cv$Num 2) (cv_abs (cv_integer_ABS cv_arg))) (cv$Num 1))
         (cv_mul (cv$Num 2) (cv_abs (cv_integer_ABS cv_arg)))) -/
def cv_num_list_enc_dec_int_enc (cv_arg : cv) : cv :=
  cv_num_list_enc_dec_num_enc
    (cv_if (cv_int_lt cv_arg (cv.Num 0)) (cv_add (cv_mul (cv.Num 2) (cv_abs (cv_integer_ABS cv_arg))) (cv.Num 1))
      (cv_mul (cv.Num 2) (cv_abs (cv_integer_ABS cv_arg))))

/- HOL4: ∀cv_arg. cv_num_list_enc_dec_word_enc cv_arg = cv_num_list_enc_dec_num_enc cv_arg -/
def cv_num_list_enc_dec_word_enc (cv_arg : cv) : cv := cv_num_list_enc_dec_num_enc cv_arg

/- HOL4: ∀cv_x.
    cv_backend_enc_dec_lab_to_target_shmem_info_num_enc cv_x =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc cv_x))
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv_num_list_enc_dec_word_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes cv_x))
               (cv$Pair (cv$Num 1)
                  (cv$Pair
                     (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg cv_x))
                     (cv$Pair (cv$Num 1)
                        (cv$Pair
                           (cv_num_list_enc_dec_int_enc
                              (cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off cv_x))
                           (cv$Pair (cv$Num 1)
                              (cv$Pair
                                 (cv_num_list_enc_dec_num_enc
                                    (cv_lab_to_target_recordtype.shmem_info_num.seldef.reg cv_x))
                                 (cv_num_list_enc_dec_num_enc
                                    (cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc cv_x))))))))))) -/
def cv_backend_enc_dec_lab_to_target_shmem_info_num_enc (cv_x : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.entry_pc cv_x))
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv_num_list_enc_dec_word_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.nbytes cv_x))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_reg cv_x))
              (cv.Pair (cv.Num 1)
                (cv.Pair (cv_num_list_enc_dec_int_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.addr_off cv_x))
                  (cv.Pair (cv.Num 1)
                    (cv.Pair (cv_num_list_enc_dec_num_enc (cv_lab_to_target_recordtype.shmem_info_num.seldef.reg cv_x))
                      (cv_num_list_enc_dec_num_enc
                        (cv_lab_to_target_recordtype.shmem_info_num.seldef.exit_pc cv_x)))))))))))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_lam_lam_Append_lab_to_ta cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv_backend_enc_dec_lab_to_target_shmem_info_num_enc (cv_fst cv_x_v))
            (cv_FOLDR_lam_lam_Append_lab_to_ta (cv_snd cv_x_v) cv_x_e))) cv_x_e -/
def cv_FOLDR_lam_lam_Append_lab_to_ta (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv.Pair (cv.Num 1)
      (cv.Pair (cv_backend_enc_dec_lab_to_target_shmem_info_num_enc (cv_fst cv_x_v))
        (cv_FOLDR_lam_lam_Append_lab_to_ta (cv_snd cv_x_v) cv_x_e)))
    cv_x_e

/- HOL4: ∀cv_x_xs.
    cv_list_enc_lab_to_target_shmem_i cv_x_xs =
    cv$Pair (cv$Num 1)
      (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv_LENGTH cv_x_xs) (cv$Num 0)))
         (cv_FOLDR_lam_lam_Append_lab_to_ta cv_x_xs (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_list_enc_lab_to_target_shmem_i (cv_x_xs : cv) : cv :=
  cv.Pair (cv.Num 1)
    (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv_LENGTH cv_x_xs) (cv.Num 0)))
      (cv_FOLDR_lam_lam_Append_lab_to_ta cv_x_xs (cv.Pair (cv.Num 0) (cv.Num 0))))

/- HOL4: ∀cv_x_v cv_y_name cv_x_i.
    cv_INDEX_FIND_0_lam___store_list cv_x_v cv_y_name cv_x_i =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_eq (cv_fst cv_x_v) cv_y_name) (cv$Pair (cv$Num 1) (cv$Pair cv_x_i (cv_fst cv_x_v)))
         (cv_INDEX_FIND_0_lam___store_list (cv_snd cv_x_v) cv_y_name (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_INDEX_FIND_0_lam___store_list (cv_x_v : cv) (cv_y_name : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_eq (cv_fst cv_x_v) cv_y_name) (cv.Pair (cv.Num 1) (cv.Pair cv_x_i (cv_fst cv_x_v)))
      (cv_INDEX_FIND_0_lam___store_list (cv_snd cv_x_v) cv_y_name (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_i.
    cv_genlist_0_lam___2 cv_x_v cv_x_i =
    cv_if (cv_lt (cv$Num 0) cv_x_v)
      (let
         cv0 = cv_sub cv_x_v (cv$Num 1)
       in
         cv$Pair (cv_mul (cv$Num 2) cv_x_i) (cv_genlist_0_lam___2 cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam___2 (cv_x_v : cv) (cv_x_i : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_x_v)
    (let cv0 := cv_sub cv_x_v (cv.Num 1);
    cv.Pair (cv_mul (cv.Num 2) cv_x_i) (cv_genlist_0_lam___2 cv0 (cv_add cv_x_i (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_acc.
    cv_lab_to_target_zero_labs_acc_of cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) cv_acc
               (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_v)))) cv_acc
                     (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) cv_acc)) (cv$Num 0))) cv_acc)
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
               (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_acc
                  (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0) cv_acc)) (cv$Num 0))
            (cv_if (cv_ispair (cv_snd cv_v))
               (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd cv_v))) cv_acc
                  (cv_insert (cv_fst (cv_snd cv_v)) (cv$Num 0) cv_acc)) (cv$Num 0)))) cv_acc -/
def cv_lab_to_target_zero_labs_acc_of (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) cv_acc
          (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_v)))) cv_acc
              (cv_insert (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0) cv_acc))
            (cv.Num 0)))
        cv_acc)
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_acc
            (cv_insert (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0) cv_acc))
          (cv.Num 0))
        (cv_if (cv_ispair (cv_snd cv_v))
          (cv_if (cv_lt (cv.Num 0) (cv_snd (cv_snd cv_v))) cv_acc (cv_insert (cv_fst (cv_snd cv_v)) (cv.Num 0) cv_acc))
          (cv.Num 0))))
    cv_acc

/- HOL4: ∀cv_v cv_acc.
    cv_lab_to_target_line_get_zero_labs_acc cv_v cv_acc =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_lab_to_target_zero_labs_acc_of (cv_fst (cv_snd cv_v)) cv_acc) cv_acc)
      (cv_if (cv_ispair cv_v) cv_acc (cv$Num 0)) -/
def cv_lab_to_target_line_get_zero_labs_acc (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_lab_to_target_zero_labs_acc_of (cv_fst (cv_snd cv_v)) cv_acc) cv_acc)
    (cv_if (cv_ispair cv_v) cv_acc (cv.Num 0))

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_line_get_zero_labs_acc cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_lab_to_target_line_get_zero_labs_acc (cv_fst cv_x_v) (cv_FOLDR_line_get_zero_labs_acc (cv_snd cv_x_v) cv_x_e))
      cv_x_e -/
def cv_FOLDR_line_get_zero_labs_acc (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_lab_to_target_line_get_zero_labs_acc (cv_fst cv_x_v) (cv_FOLDR_line_get_zero_labs_acc (cv_snd cv_x_v) cv_x_e))
    cv_x_e

/- HOL4: ∀cv_v cv_acc.
    cv_lab_to_target_sec_get_zero_labs_acc cv_v cv_acc =
    cv_if (cv_ispair cv_v) (cv_FOLDR_line_get_zero_labs_acc (cv_fst (cv_snd cv_v)) cv_acc) (cv$Num 0) -/
def cv_lab_to_target_sec_get_zero_labs_acc (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_FOLDR_line_get_zero_labs_acc (cv_fst (cv_snd cv_v)) cv_acc) (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDR_sec_get_zero_labs_acc_LN cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v)
      (cv_lab_to_target_sec_get_zero_labs_acc (cv_fst cv_x_v) (cv_FOLDR_sec_get_zero_labs_acc_LN (cv_snd cv_x_v) cv_x_e))
      cv_x_e -/
def cv_FOLDR_sec_get_zero_labs_acc_LN (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_lab_to_target_sec_get_zero_labs_acc (cv_fst cv_x_v) (cv_FOLDR_sec_get_zero_labs_acc_LN (cv_snd cv_x_v) cv_x_e))
    cv_x_e

/- HOL4: ∀cv_appl cv_v.
    cv_export_emit_symbol cv_appl cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv$Pair (cv$Num 1)
               (cv$Pair cv_appl
                  (cv$Pair (cv$Num 0)
                     (cv$Pair
                        (cv_mlstring_strcat
                           (cv_mlstring_strcat
                              (cv_mlstring_strcat
                                 (cv_mlstring_strcat
                                    (cv_mlstring_strcat
                                       (cv_mlstring_strcat
                                          (cv$Pair (cv$Num 0)
                                             (cv$Pair (cv$Num 32)
                                                (cv$Pair (cv$Num 32)
                                                   (cv$Pair (cv$Num 32)
                                                      (cv$Pair (cv$Num 32)
                                                         (cv$Pair (cv$Num 109)
                                                            (cv$Pair (cv$Num 97)
                                                               (cv$Pair (cv$Num 107)
                                                                  (cv$Pair (cv$Num 101)
                                                                     (cv$Pair (cv$Num 115)
                                                                        (cv$Pair (cv$Num 121)
                                                                           (cv$Pair (cv$Num 109)
                                                                              (cv$Pair (cv$Num 40) (cv$Num 0))))))))))))))
                                          (cv_fst (cv_snd cv_v)))
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 44) (cv$Pair (cv$Num 32) (cv$Num 0)))))
                                    (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv_v)))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 44) (cv$Pair (cv$Num 32) (cv$Num 0)))))
                              (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 41) (cv$Pair (cv$Num 10) (cv$Num 0))))) (cv$Num 0)))))
            (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_export_emit_symbol (cv_appl : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv.Pair (cv.Num 1)
          (cv.Pair cv_appl
            (cv.Pair (cv.Num 0)
              (cv.Pair
                (cv_mlstring_strcat
                  (cv_mlstring_strcat
                    (cv_mlstring_strcat
                      (cv_mlstring_strcat
                        (cv_mlstring_strcat
                          (cv_mlstring_strcat
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv.Num 32)
                                (cv.Pair (cv.Num 32)
                                  (cv.Pair (cv.Num 32)
                                    (cv.Pair (cv.Num 32)
                                      (cv.Pair (cv.Num 109)
                                        (cv.Pair (cv.Num 97)
                                          (cv.Pair (cv.Num 107)
                                            (cv.Pair (cv.Num 101)
                                              (cv.Pair (cv.Num 115)
                                                (cv.Pair (cv.Num 121)
                                                  (cv.Pair (cv.Num 109) (cv.Pair (cv.Num 40) (cv.Num 0))))))))))))))
                            (cv_fst (cv_snd cv_v)))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 44) (cv.Pair (cv.Num 32) (cv.Num 0)))))
                        (cv_mlint_num_to_str (cv_fst (cv_snd (cv_snd cv_v)))))
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 44) (cv.Pair (cv.Num 32) (cv.Num 0)))))
                    (cv_mlint_num_to_str (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 41) (cv.Pair (cv.Num 10) (cv.Num 0)))))
                (cv.Num 0)))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_x_e.
    cv_FOLDL_emit_symbol_Nil cv_x_v cv_x_e =
    cv_if (cv_ispair cv_x_v) (cv_FOLDL_emit_symbol_Nil (cv_snd cv_x_v) (cv_export_emit_symbol cv_x_e (cv_fst cv_x_v)))
      cv_x_e -/
def cv_FOLDL_emit_symbol_Nil (cv_x_v : cv) (cv_x_e : cv) : cv :=
  cv_if (cv_ispair cv_x_v) (cv_FOLDL_emit_symbol_Nil (cv_snd cv_x_v) (cv_export_emit_symbol cv_x_e (cv_fst cv_x_v)))
    cv_x_e

/- HOL4: ∀cv_l.
    cv_lab_filter_not_skip cv_l =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_l))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_l)) (cv$Num 1)
         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_l)))) (cv$Num 1)
            (cv_if (cv_ispair (cv_fst (cv_snd cv_l)))
               (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_fst (cv_snd cv_l))))) (cv$Num 1)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_l))))) (cv$Num 1)
                     (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_l))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_l))))) (cv$Num 1) (cv$Num 0)) (cv$Num 0))))
               (cv$Num 0)))) (cv_if (cv_ispair cv_l) (cv$Num 1) (cv$Num 0)) -/
def cv_lab_filter_not_skip (cv_l : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_l))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_l)) (cv.Num 1)
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_l)))) (cv.Num 1)
        (cv_if (cv_ispair (cv_fst (cv_snd cv_l)))
          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_fst (cv_snd cv_l))))) (cv.Num 1)
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_fst (cv_snd cv_l))))) (cv.Num 1)
              (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_l))))
                (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_l))))) (cv.Num 1) (cv.Num 0)) (cv.Num 0))))
          (cv.Num 0))))
    (cv_if (cv_ispair cv_l) (cv.Num 1) (cv.Num 0))

/- HOL4: ∀cv_x_v.
    cv_FILTER_not_skip cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_lab_filter_not_skip (cv_fst cv_x_v)) (cv$Pair (cv_fst cv_x_v) (cv_FILTER_not_skip (cv_snd cv_x_v)))
         (cv_FILTER_not_skip (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_FILTER_not_skip (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_lab_filter_not_skip (cv_fst cv_x_v)) (cv.Pair (cv_fst cv_x_v) (cv_FILTER_not_skip (cv_snd cv_x_v)))
      (cv_FILTER_not_skip (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam__ cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_sub (cv$Num 1) (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_fst cv_x_v)) (cv$Num 2))))
               (cv_sub (cv$Num 1) (cv_sub (cv$Num 1) (cv_mod (cv_snd (cv_fst cv_x_v)) (cv$Num 2)))) (cv$Num 0))
            (cv$Num 0)) (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v)))
         (cv_FILTER_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam__ (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_sub (cv.Num 1) (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_fst cv_x_v)) (cv.Num 2))))
          (cv_sub (cv.Num 1) (cv_sub (cv.Num 1) (cv_mod (cv_snd (cv_fst cv_x_v)) (cv.Num 2)))) (cv.Num 0))
        (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v)))
      (cv_FILTER_lam_pair_CASE_lam_lam__ (cv_snd cv_x_v)))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_word_copy_recordtype.copy_state.seldef.store_to_eq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_y_ds cv_y_cs cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam___3 cv_x_v cv_y_ds cv_y_cs =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if
               (cv_eq
                  (cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_y_cs) (cv_fst (cv_fst cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_x_v))))
               (cv_eq
                  (cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_y_ds) (cv_fst (cv_fst cv_x_v)))
                  (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_x_v)))) (cv$Num 0)) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_snd cv_x_v) cv_y_ds cv_y_cs))
         (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_snd cv_x_v) cv_y_ds cv_y_cs)) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_x_v : cv) (cv_y_ds : cv) (cv_y_cs : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if
          (cv_eq (cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_y_cs) (cv_fst (cv_fst cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_x_v))))
          (cv_eq (cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_y_ds) (cv_fst (cv_fst cv_x_v)))
            (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_x_v))))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_snd cv_x_v) cv_y_ds cv_y_cs))
      (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_snd cv_x_v) cv_y_ds cv_y_cs))
    (cv.Num 0)

/- HOL4: ∀cv_y_v0 cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam___2 cv_x_v cv_y_v0 =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_fst cv_x_v)) cv_y_v0)) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_snd cv_x_v) cv_y_v0))
         (cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_snd cv_x_v) cv_y_v0)) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_x_v : cv) (cv_y_v0 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_if (cv_ispair (cv_fst cv_x_v)) (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_fst cv_x_v)) cv_y_v0)) (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_snd cv_x_v) cv_y_v0))
      (cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_snd cv_x_v) cv_y_v0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_word_cse_recordtype.knowledge.seldef.gets_mem (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_y_d2 cv_x_v.
    cv_FILTER_lam_pair_CASE_lam_lam___1 cv_x_v cv_y_d2 =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_eq (cv_ALOOKUP (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_y_d2) (cv_fst (cv_fst cv_x_v)))
               (cv$Pair (cv$Num 1) (cv_snd (cv_fst cv_x_v)))) (cv$Num 0))
         (cv$Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_snd cv_x_v) cv_y_d2))
         (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_snd cv_x_v) cv_y_d2)) (cv$Num 0) -/
def cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_x_v : cv) (cv_y_d2 : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_eq (cv_ALOOKUP (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_y_d2) (cv_fst (cv_fst cv_x_v)))
          (cv.Pair (cv.Num 1) (cv_snd (cv_fst cv_x_v))))
        (cv.Num 0))
      (cv.Pair (cv_fst cv_x_v) (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_snd cv_x_v) cv_y_d2))
      (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_snd cv_x_v) cv_y_d2))
    (cv.Num 0)

/- HOL4: ∀cv_x_v cv_y_labs.
    cv_EVERY_lam_pair_CASE_lam_lam_LE cv_x_v cv_y_labs =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (let
               cv0 = cv_lookup (cv_fst (cv_fst cv_x_v)) cv_y_labs
             in
               cv_if (cv_ispair cv0) (cv_sub (cv$Num 1) (cv_eq (cv_lookup (cv$Num 0) (cv_snd cv0)) (cv$Num 0)))
                 (cv$Num 0)) (cv$Num 0)) (cv_EVERY_lam_pair_CASE_lam_lam_LE (cv_snd cv_x_v) cv_y_labs) (cv$Num 0))
      (cv$Num 1) -/
def cv_EVERY_lam_pair_CASE_lam_lam_LE (cv_x_v : cv) (cv_y_labs : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (let cv0 := cv_lookup (cv_fst (cv_fst cv_x_v)) cv_y_labs;
        cv_if (cv_ispair cv0) (cv_sub (cv.Num 1) (cv_eq (cv_lookup (cv.Num 0) (cv_snd cv0)) (cv.Num 0))) (cv.Num 0))
        (cv.Num 0))
      (cv_EVERY_lam_pair_CASE_lam_lam_LE (cv_snd cv_x_v) cv_y_labs) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_x_v.
    cv_EVERY_lam_pair_CASE_lam_lam_CO cv_x_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if
         (cv_if (cv_ispair (cv_fst cv_x_v))
            (cv_if (cv_reg_alloc_is_phy_var (cv_fst (cv_fst cv_x_v)))
               (cv_eq (cv_snd (cv_fst cv_x_v)) (cv_div (cv_fst (cv_fst cv_x_v)) (cv$Num 2))) (cv$Num 1)) (cv$Num 0))
         (cv_EVERY_lam_pair_CASE_lam_lam_CO (cv_snd cv_x_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam_pair_CASE_lam_lam_CO (cv_x_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if
      (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_reg_alloc_is_phy_var (cv_fst (cv_fst cv_x_v)))
          (cv_eq (cv_snd (cv_fst cv_x_v)) (cv_div (cv_fst (cv_fst cv_x_v)) (cv.Num 2))) (cv.Num 1))
        (cv.Num 0))
      (cv_EVERY_lam_pair_CASE_lam_lam_CO (cv_snd cv_x_v)) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_x_v cv_y_v.
    cv_EVERY_lam___IN_LIST_TO_SET cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_sub (cv$Num 1) (cv_list_mem (cv_fst cv_x_v) cv_y_v))
         (cv_EVERY_lam___IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam___IN_LIST_TO_SET (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_sub (cv.Num 1) (cv_list_mem (cv_fst cv_x_v) cv_y_v))
      (cv_EVERY_lam___IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_v) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_x_v cv_y_m.
    cv_EVERY_lam____MAP_FST_toAList_S cv_x_v cv_y_m =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_sub (cv$Num 1) (cv_lt (cv_fst cv_x_v) cv_y_m))
         (cv_EVERY_lam____MAP_FST_toAList_S (cv_snd cv_x_v) cv_y_m) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam____MAP_FST_toAList_S (cv_x_v : cv) (cv_y_m : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_sub (cv.Num 1) (cv_lt (cv_fst cv_x_v) cv_y_m)) (cv_EVERY_lam____MAP_FST_toAList_S (cv_snd cv_x_v) cv_y_m)
      (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_canon cv_write_to_reg.
    cv_word_cse_keep_data cv_canon cv_write_to_reg = cv_sub (cv$Num 1) (cv_ispair (cv_lookup cv_write_to_reg cv_canon)) -/
def cv_word_cse_keep_data (cv_canon : cv) (cv_write_to_reg : cv) : cv :=
  cv_sub (cv.Num 1) (cv_ispair (cv_lookup cv_write_to_reg cv_canon))

/- HOL4: ∀cv_x_v cv_y_v.
    cv_EVERY_keep_data_recordtype_kno cv_x_v cv_y_v =
    cv_if (cv_ispair cv_x_v)
      (cv_if (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_y_v) (cv_fst cv_x_v))
         (cv_EVERY_keep_data_recordtype_kno (cv_snd cv_x_v) cv_y_v) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_keep_data_recordtype_kno (cv_x_v : cv) (cv_y_v : cv) : cv :=
  cv_if (cv_ispair cv_x_v)
    (cv_if (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_y_v) (cv_fst cv_x_v))
      (cv_EVERY_keep_data_recordtype_kno (cv_snd cv_x_v) cv_y_v) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv. cv_export_comm_strlit cv = cv$Pair (cv$Num 0) (cv$Pair (cv$Num 44) (cv$Num 0)) -/
def cv_export_comm_strlit (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 44) (HOL.cv.Num 0))

/- HOL4: ∀cv. cv_export_newl_strlit cv = cv$Pair (cv$Num 0) (cv$Pair (cv$Num 10) (cv$Num 0)) -/
def cv_export_newl_strlit (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 10) (HOL.cv.Num 0))

/- HOL4: ∀cv_n. cv_export_word_to_string cv_n = cv_mlint_num_to_str cv_n -/
def cv_export_word_to_string (cv_n : cv) : cv := cv_mlint_num_to_str cv_n

/- HOL4: ∀cv_x.
    cv_comma_cat_word_to_string cv_x =
    cv_if (cv_ispair cv_x)
      (cv_if (cv_ispair (cv_snd cv_x))
         (cv$Pair (cv_export_word_to_string (cv_fst cv_x))
            (cv$Pair (cv_export_comm_strlit (cv$Num 0))
               (cv_comma_cat_word_to_string (cv$Pair (cv_fst (cv_snd cv_x)) (cv_snd (cv_snd cv_x))))))
         (cv$Pair (cv_export_word_to_string (cv_fst cv_x)) (cv$Pair (cv_export_newl_strlit (cv$Num 0)) (cv$Num 0))))
      (cv$Pair (cv_export_newl_strlit (cv$Num 0)) (cv$Num 0)) -/
def cv_comma_cat_word_to_string (cv_x : cv) : cv :=
  cv_if (cv_ispair cv_x)
    (cv_if (cv_ispair (cv_snd cv_x))
      (cv.Pair (cv_export_word_to_string (cv_fst cv_x))
        (cv.Pair (cv_export_comm_strlit (cv.Num 0))
          (cv_comma_cat_word_to_string (cv.Pair (cv_fst (cv_snd cv_x)) (cv_snd (cv_snd cv_x))))))
      (cv.Pair (cv_export_word_to_string (cv_fst cv_x)) (cv.Pair (cv_export_newl_strlit (cv.Num 0)) (cv.Num 0))))
    (cv.Pair (cv_export_newl_strlit (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_word_directive cv_ls.
    cv_words_line_word cv_word_directive cv_ls =
    cv$Pair (cv$Num 0) (cv$Pair cv_word_directive (cv_comma_cat_word_to_string cv_ls)) -/
def cv_words_line_word (cv_word_directive : cv) (cv_ls : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair cv_word_directive (cv_comma_cat_word_to_string cv_ls))

/- HOL4: ∀cv_b.
    cv_export_byte_to_string cv_b =
    cv$Pair (cv$Num 0)
      (cv$Pair (cv$Num 48)
         (cv$Pair (cv$Num 120)
            (cv$Pair (cv_mlint_toChar (cv_div cv_b (cv$Num 16)))
               (cv$Pair (cv_mlint_toChar (cv_mod cv_b (cv$Num 16))) (cv$Num 0))))) -/
def cv_export_byte_to_string (cv_b : cv) : cv :=
  cv.Pair (cv.Num 0)
    (cv.Pair (cv.Num 48)
      (cv.Pair (cv.Num 120)
        (cv.Pair (cv_mlint_toChar (cv_div cv_b (cv.Num 16)))
          (cv.Pair (cv_mlint_toChar (cv_mod cv_b (cv.Num 16))) (cv.Num 0)))))

/- HOL4: ∀cv_x.
    cv_comma_cat_byte_to_string cv_x =
    cv_if (cv_ispair cv_x)
      (cv_if (cv_ispair (cv_snd cv_x))
         (cv$Pair (cv_export_byte_to_string (cv_fst cv_x))
            (cv$Pair (cv_export_comm_strlit (cv$Num 0))
               (cv_comma_cat_byte_to_string (cv$Pair (cv_fst (cv_snd cv_x)) (cv_snd (cv_snd cv_x))))))
         (cv$Pair (cv_export_byte_to_string (cv_fst cv_x)) (cv$Pair (cv_export_newl_strlit (cv$Num 0)) (cv$Num 0))))
      (cv$Pair (cv_export_newl_strlit (cv$Num 0)) (cv$Num 0)) -/
def cv_comma_cat_byte_to_string (cv_x : cv) : cv :=
  cv_if (cv_ispair cv_x)
    (cv_if (cv_ispair (cv_snd cv_x))
      (cv.Pair (cv_export_byte_to_string (cv_fst cv_x))
        (cv.Pair (cv_export_comm_strlit (cv.Num 0))
          (cv_comma_cat_byte_to_string (cv.Pair (cv_fst (cv_snd cv_x)) (cv_snd (cv_snd cv_x))))))
      (cv.Pair (cv_export_byte_to_string (cv_fst cv_x)) (cv.Pair (cv_export_newl_strlit (cv.Num 0)) (cv.Num 0))))
    (cv.Pair (cv_export_newl_strlit (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_word_directive cv_ls.
    cv_words_line_byte cv_word_directive cv_ls =
    cv$Pair (cv$Num 0) (cv$Pair cv_word_directive (cv_comma_cat_byte_to_string cv_ls)) -/
def cv_words_line_byte (cv_word_directive : cv) (cv_ls : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair cv_word_directive (cv_comma_cat_byte_to_string cv_ls))

/- HOL4: ∀cv_v.
    cv_word_unreach_dest_Seq_Move cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                           (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                                 (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v)))) (cv$Num 0)
                                    (cv$Pair (cv$Num 1)
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                          (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0)
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0))))))))
      (cv$Num 0) -/
def cv_word_unreach_dest_Seq_Move (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                    (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                      (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v)))) (cv.Num 0)
                        (cv.Pair (cv.Num 1)
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv.Pair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd cv_v)))))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0)
            (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0))))))))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_acc.
    cv_misc_anub cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_list_mem (cv_fst (cv_fst cv_v)) cv_acc) (cv_misc_anub (cv_snd cv_v) cv_acc)
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
               (cv_misc_anub (cv_snd cv_v) (cv$Pair (cv_fst (cv_fst cv_v)) cv_acc)))) (cv$Num 0)) (cv$Num 0) -/
def cv_misc_anub (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_list_mem (cv_fst (cv_fst cv_v)) cv_acc) (cv_misc_anub (cv_snd cv_v) cv_acc)
        (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)))
          (cv_misc_anub (cv_snd cv_v) (cv.Pair (cv_fst (cv_fst cv_v)) cv_acc))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_l1 cv_l2.
    cv_word_unreach_merge_moves cv_l1 cv_l2 =
    (let cv0 = cv_MAP_lam_pair_CASE_lam_lam_LET_ cv_l2 cv_l1 in cv_misc_anub (cv_APPEND cv0 cv_l1) (cv$Num 0)) -/
def cv_word_unreach_merge_moves (cv_l1 : cv) (cv_l2 : cv) : cv :=
  let cv0 := cv_MAP_lam_pair_CASE_lam_lam_LET_ cv_l2 cv_l1;
  cv_misc_anub (cv_APPEND cv0 cv_l1) (cv.Num 0)

/- HOL4: ∀cv_p1 cv_p2.
    cv_word_unreach_SimpSeq cv_p1 cv_p2 =
    (let
       cv0 = cv$Pair (cv$Num 9) (cv$Pair cv_p1 cv_p2)
     in
       cv_if (cv_eq cv_p2 (cv$Num 0)) cv_p1
         (cv_if (cv_ispair cv_p1)
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p1))
               (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p1)) cv0
                  (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p1))
                     (cv_if (cv_lt (cv$Num 16) (cv_fst cv_p1)) (cv_if (cv_lt (cv$Num 17) (cv_fst cv_p1)) cv0 cv_p1)
                        cv_p1) (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p1)) cv_p1 cv0)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p1)) cv0
                  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_p1)) cv0
                     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_p1)) cv0
                        (let
                           cv1 = cv_word_unreach_dest_Seq_Move cv_p2
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_snd cv1))
                                (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                   (let
                                      cv2 =
                                        cv_word_unreach_merge_moves (cv_snd (cv_snd cv_p1))
                                          (cv_fst (cv_snd (cv_snd cv1)))
                                    in
                                      cv_if (cv_eq (cv_snd (cv_snd (cv_snd cv1))) (cv$Num 0))
                                        (cv$Pair (cv$Num 1)
                                           (cv$Pair (cv_max (cv_fst (cv_snd cv_p1)) (cv_fst (cv_snd cv1))) cv2))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair
                                              (cv$Pair (cv$Num 1)
                                                 (cv$Pair (cv_max (cv_fst (cv_snd cv_p1)) (cv_fst (cv_snd cv1))) cv2))
                                              (cv_snd (cv_snd (cv_snd cv1)))))) (cv$Num 0)) (cv$Num 0)) cv0)))))
            (cv_if (cv_lt (cv$Num 0) cv_p1) cv0 cv_p2))) -/
def cv_word_unreach_SimpSeq (cv_p1 : cv) (cv_p2 : cv) : cv :=
  let cv0 := cv.Pair (cv.Num 9) (cv.Pair cv_p1 cv_p2);
  cv_if (cv_eq cv_p2 (cv.Num 0)) cv_p1
    (cv_if (cv_ispair cv_p1)
      (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p1))
        (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p1)) cv0
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p1))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_p1)) (cv_if (cv_lt (cv.Num 17) (cv_fst cv_p1)) cv0 cv_p1) cv_p1)
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p1)) cv_p1 cv0)))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p1)) cv0
          (cv_if (cv_lt (cv.Num 3) (cv_fst cv_p1)) cv0
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_p1)) cv0
              (let cv1 := cv_word_unreach_dest_Seq_Move cv_p2;
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_snd cv1))
                  (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                    (let cv2 := cv_word_unreach_merge_moves (cv_snd (cv_snd cv_p1)) (cv_fst (cv_snd (cv_snd cv1)));
                    cv_if (cv_eq (cv_snd (cv_snd (cv_snd cv1))) (cv.Num 0))
                      (cv.Pair (cv.Num 1) (cv.Pair (cv_max (cv_fst (cv_snd cv_p1)) (cv_fst (cv_snd cv1))) cv2))
                      (cv.Pair (cv.Num 9)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv.Pair (cv_max (cv_fst (cv_snd cv_p1)) (cv_fst (cv_snd cv1))) cv2))
                          (cv_snd (cv_snd (cv_snd cv1))))))
                    (cv.Num 0))
                  (cv.Num 0))
                cv0)))))
      (cv_if (cv_lt (cv.Num 0) cv_p1) cv0 cv_p2))

/- HOL4: ∀cv_v cv_acc.
    cv_word_unreach_Seq_assoc_right cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 25)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) cv_acc)
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 24)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) cv_acc))
                  (cv_word_unreach_SimpSeq
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) cv_acc))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc)
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) cv_acc))
                  (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     cv_acc)))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 19)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))) cv_acc)
                     (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 17) (cv_snd cv_v)) cv_acc))
                  (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 16) (cv_snd cv_v)) cv_acc))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc)
                     (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 14) (cv_snd cv_v)) cv_acc))
                  (cv_word_unreach_SimpSeq
                     (cv$Pair (cv$Num 13)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) cv_acc))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc)
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 11)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
                                 (cv_snd (cv_snd (cv_snd cv_v)))))) cv_acc))
                  (cv_word_unreach_SimpSeq
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair
                                    (cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Num 0))
                                    (cv_word_unreach_Seq_assoc_right (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Num 0))))))) cv_acc))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd cv_v))
                        (cv_word_unreach_Seq_assoc_right (cv_snd (cv_snd cv_v)) cv_acc))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_word_unreach_SimpSeq
                                       (cv$Pair (cv$Num 8)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                                      (cv$Pair
                                                         (cv_word_unreach_Seq_assoc_right
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                                            (cv$Num 0))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                      (cv_if
                                                         (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                         (cv_if
                                                            (cv_ispair
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                            (cv_if
                                                               (cv_ispair
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                               (cv$Pair (cv$Num 1)
                                                                  (cv$Pair
                                                                     (cv_fst
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                                     (cv$Pair
                                                                        (cv_word_unreach_Seq_assoc_right
                                                                           (cv_fst
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                                           (cv$Num 0))
                                                                        (cv$Pair
                                                                           (cv_fst
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                           (cv_snd
                                                                              (cv_snd
                                                                                 (cv_snd
                                                                                    (cv_snd
                                                                                       (cv_snd
                                                                                          (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))))
                                       cv_acc) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv_word_unreach_SimpSeq
                     (cv$Pair (cv$Num 7) (cv_word_unreach_Seq_assoc_right (cv_snd cv_v) (cv$Num 0))) cv_acc)))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc)
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc))
                  (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     cv_acc))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv_word_unreach_SimpSeq
                        (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))) cv_acc)
                     (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 2) (cv_snd cv_v)) cv_acc))
                  (cv_word_unreach_SimpSeq (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     cv_acc))))) (cv_if (cv_lt (cv$Num 0) cv_v) (cv_word_unreach_SimpSeq (cv$Num 18) cv_acc) cv_acc) -/
def cv_word_unreach_Seq_assoc_right : cv → cv → cv
  | cv_v, cv_acc =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq
                  (cv.Pair (cv.Num 25)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  cv_acc)
                (cv_word_unreach_SimpSeq
                  (cv.Pair (cv.Num 24)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  cv_acc))
              (cv_word_unreach_SimpSeq
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                cv_acc))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc)
                (cv_word_unreach_SimpSeq
                  (cv.Pair (cv.Num 21)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                  cv_acc))
              (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                cv_acc)))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq
                  (cv.Pair (cv.Num 19)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                  cv_acc)
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 17) (cv_snd cv_v)) cv_acc))
              (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 16) (cv_snd cv_v)) cv_acc))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc)
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 14) (cv_snd cv_v)) cv_acc))
              (cv_word_unreach_SimpSeq
                (cv.Pair (cv.Num 13)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                cv_acc)))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv_word_unreach_SimpSeq (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc
              else
                cv_word_unreach_SimpSeq
                  (cv.Pair (cv.Num 11)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                        (cv_snd (cv_snd (cv_snd cv_v))))))
                  cv_acc
            else
              cv_word_unreach_SimpSeq
                (cv.Pair (cv.Num 10)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair
                          (cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
                          (cv_word_unreach_Seq_assoc_right (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Num 0)))))))
                cv_acc
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv_word_unreach_Seq_assoc_right (cv_fst (cv_snd cv_v))
                  (cv_word_unreach_Seq_assoc_right (cv_snd (cv_snd cv_v)) cv_acc)
              else
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          cv_word_unreach_SimpSeq
                            (cv.Pair (cv.Num 8)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                      (cv.Pair
                                        (cv_word_unreach_Seq_assoc_right
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv.Num 0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                                        if h :
                                            c2b
                                              (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                          if h :
                                              c2b
                                                (cv_ispair
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                                            cv.Pair (cv.Num 1)
                                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                (cv.Pair
                                                  (cv_word_unreach_Seq_assoc_right
                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                    (cv.Num 0))
                                                  (cv.Pair
                                                    (cv_fst
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                    (cv_snd
                                                      (cv_snd
                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                          else cv.Num 0
                                        else cv.Num 0
                                      else cv.Num 0
                                    else cv.Num 0)))))
                            cv_acc
                        else cv.Num 0
                      else cv.Num 0
                    else cv.Num 0
                  else cv.Num 0
                else
                  cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
            else
              cv_word_unreach_SimpSeq (cv.Pair (cv.Num 7) (cv_word_unreach_Seq_assoc_right (cv_snd cv_v) (cv.Num 0)))
                cv_acc
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc)
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc))
              (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                cv_acc))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  cv_acc)
                (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 2) (cv_snd cv_v)) cv_acc))
              (cv_word_unreach_SimpSeq (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                cv_acc))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv_word_unreach_SimpSeq (cv.Num 18) cv_acc) cv_acc
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_e. cv_word_unreach_remove_unreach cv_e = cv_word_unreach_Seq_assoc_right cv_e (cv$Num 0) -/
def cv_word_unreach_remove_unreach (cv_e : cv) : cv := cv_word_unreach_Seq_assoc_right cv_e (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_to_word_recordtype.config.seldef.reg_alg cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_word_to_word_recordtype.config.seldef.reg_alg (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_to_word_recordtype.config.seldef.col_oracle cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_word_to_word_recordtype.config.seldef.col_oracle (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_n cv_col.
    cv_word_to_word_next_n_oracle cv_n cv_col =
    cv_if (cv_sub (cv$Num 1) (cv_lt (cv_LENGTH cv_col) cv_n)) (cv$Pair (cv_TAKE cv_n cv_col) (cv_DROP cv_n cv_col))
      (cv$Pair (cv_REPLICATE cv_n (cv$Num 0)) (cv$Num 0)) -/
def cv_word_to_word_next_n_oracle (cv_n : cv) (cv_col : cv) : cv :=
  cv_if (cv_sub (cv.Num 1) (cv_lt (cv_LENGTH cv_col) cv_n)) (cv.Pair (cv_TAKE cv_n cv_col) (cv_DROP cv_n cv_col))
    (cv.Pair (cv_REPLICATE cv_n (cv.Num 0)) (cv.Num 0))

/- HOL4: ∀cv_dest cv_arg_count cv_k.
    cv_word_to_stack_stack_arg_count cv_dest cv_arg_count cv_k =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_dest)) (cv_sub (cv_sub cv_arg_count (cv$Num 1)) cv_k)
      (cv_if (cv_ispair cv_dest) (cv_sub cv_arg_count cv_k) (cv$Num 0)) -/
def cv_word_to_stack_stack_arg_count (cv_dest : cv) (cv_arg_count : cv) (cv_k : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_dest)) (cv_sub (cv_sub cv_arg_count (cv.Num 1)) cv_k)
    (cv_if (cv_ispair cv_dest) (cv_sub cv_arg_count cv_k) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_word_to_stack_recordtype.config.seldef.stack_frame_size cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv$Num 0) -/
def cv_word_to_stack_recordtype.config.seldef.stack_frame_size (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd cv_v) (cv.Num 0)

/- HOL4: ∀cv_v. cv_word_to_stack_recordtype.config.seldef.bitmaps_length cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_word_to_stack_recordtype.config.seldef.bitmaps_length (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv. cv_word_to_stack_perf_rsp cv = cv$Num 14 -/
def cv_word_to_stack_perf_rsp (cv : HOL.cv) : HOL.cv := HOL.cv.Num 14

/- HOL4: ∀cv. cv_word_to_stack_perf_rbp cv = cv$Num 15 -/
def cv_word_to_stack_perf_rbp (cv : HOL.cv) : HOL.cv := HOL.cv.Num 15

/- HOL4: ∀cv_ws cv_v.
    cv_word_to_stack_insert_bitmap cv_ws cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_LENGTH cv_ws
       in
         cv$Pair
           (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_v) (cv$Pair (cv$Num 0) cv_ws))) (cv_add (cv_snd cv_v) cv0))
           (cv_snd cv_v)) (cv$Num 0) -/
def cv_word_to_stack_insert_bitmap (cv_ws : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_LENGTH cv_ws;
    cv.Pair (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Num 0) cv_ws))) (cv_add (cv_snd cv_v) cv0))
      (cv_snd cv_v))
    (cv.Num 0)

/- HOL4: ∀cv_perf. cv_word_to_stack_handler_slots cv_perf = cv_if cv_perf (cv$Num 5) (cv$Num 3) -/
def cv_word_to_stack_handler_slots (cv_perf : cv) : cv := cv_if cv_perf (cv.Num 5) (cv.Num 3)

/- HOL4: ∀cv_k cv_v.
    cv_word_to_stack_format_var cv_k cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv_snd cv_v) cv_k) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v)))
      (cv$Pair (cv$Num 0) (cv_add cv_k (cv$Num 1))) -/
def cv_word_to_stack_format_var (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv_snd cv_v) cv_k) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v)))
    (cv.Pair (cv.Num 0) (cv_add cv_k (cv.Num 1)))

/- HOL4: ∀cv_p.
    cv_word_simp_push_out_if_aux cv_p =
    cv_if (cv_ispair cv_p)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_p))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_p)) (cv$Pair cv_p (cv$Num 0))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_p)) (cv$Pair cv_p (cv$Num 0))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_p)) (cv$Pair cv_p (cv$Num 1)) (cv$Pair cv_p (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_p))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_p))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_p)) (cv$Pair cv_p (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 11)
                           (cv$Pair (cv_fst (cv_snd cv_p))
                              (cv$Pair (cv_fst (cv_word_simp_push_out_if_aux (cv_fst (cv_snd (cv_snd cv_p)))))
                                 (cv_snd (cv_snd (cv_snd cv_p)))))) (cv$Num 0)))
                  (let
                     cv0 =
                       cv$Pair (cv_word_simp_push_out_if_aux (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                         (cv_word_simp_push_out_if_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_ispair (cv_fst cv0))
                          (cv_if (cv_ispair (cv_snd cv0))
                             (cv_if (cv_snd (cv_snd cv0))
                                (cv_if (cv_snd (cv_fst cv0))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 10)
                                         (cv$Pair (cv_fst (cv_snd cv_p))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                  (cv$Pair (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0))))))) (cv$Num 1))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 10)
                                               (cv$Pair (cv_fst (cv_snd cv_p))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                        (cv$Pair (cv$Num 0) (cv_fst (cv_snd cv0)))))))
                                            (cv_fst (cv_fst cv0)))) (cv$Num 0)))
                                (cv_if (cv_snd (cv_fst cv0))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 9)
                                         (cv$Pair
                                            (cv$Pair (cv$Num 10)
                                               (cv$Pair (cv_fst (cv_snd cv_p))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                        (cv$Pair (cv_fst (cv_fst cv0)) (cv$Num 0))))))
                                            (cv_fst (cv_snd cv0)))) (cv$Num 0))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 10)
                                         (cv$Pair (cv_fst (cv_snd cv_p))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                                  (cv$Pair (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0))))))) (cv$Num 0))))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_p))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_p))
                     (let
                        cv0 = cv_word_simp_push_out_if_aux (cv_fst (cv_snd cv_p))
                      in
                        cv_if (cv_ispair cv0)
                          (cv_if (cv_snd cv0)
                             (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd cv_p)))) (cv$Num 1))
                             (let
                                cv1 = cv_word_simp_push_out_if_aux (cv_snd (cv_snd cv_p))
                              in
                                cv_if (cv_ispair cv1)
                                  (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                                  (cv$Num 0))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv_p))) (cv$Pair cv_p (cv$Num 0)) (cv$Pair cv_p (cv$Num 1))))
                  (let
                     cv0 = cv_word_simp_push_out_if_aux (cv_snd cv_p)
                   in
                     cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0))))
            (cv$Pair cv_p (cv$Num 0)))) (cv$Pair cv_p (cv$Num 0)) -/
def cv_word_simp_push_out_if_aux (cv_p : cv) : cv :=
  cv_if (cv_ispair cv_p)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_p))
      (cv_if (cv_lt (cv.Num 19) (cv_fst cv_p)) (cv.Pair cv_p (cv.Num 0))
        (cv_if (cv_lt (cv.Num 15) (cv_fst cv_p)) (cv.Pair cv_p (cv.Num 0))
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_p)) (cv.Pair cv_p (cv.Num 1)) (cv.Pair cv_p (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_p))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_p))
          (cv_if (cv_lt (cv.Num 10) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 11) (cv_fst cv_p)) (cv.Pair cv_p (cv.Num 0))
              (cv.Pair
                (cv.Pair (cv.Num 11)
                  (cv.Pair (cv_fst (cv_snd cv_p))
                    (cv.Pair (cv_fst (cv_word_simp_push_out_if_aux (cv_fst (cv_snd (cv_snd cv_p)))))
                      (cv_snd (cv_snd (cv_snd cv_p))))))
                (cv.Num 0)))
            (let cv0 :=
              cv.Pair (cv_word_simp_push_out_if_aux (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))))
                (cv_word_simp_push_out_if_aux (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_p))))));
            cv_if (cv_ispair cv0)
              (cv_if (cv_ispair (cv_fst cv0))
                (cv_if (cv_ispair (cv_snd cv0))
                  (cv_if (cv_snd (cv_snd cv0))
                    (cv_if (cv_snd (cv_fst cv0))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv_fst (cv_snd cv_p))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                (cv.Pair (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))))))
                        (cv.Num 1))
                      (cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair (cv_fst (cv_snd cv_p))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                    (cv.Pair (cv.Num 0) (cv_fst (cv_snd cv0)))))))
                            (cv_fst (cv_fst cv0))))
                        (cv.Num 0)))
                    (cv_if (cv_snd (cv_fst cv0))
                      (cv.Pair
                        (cv.Pair (cv.Num 9)
                          (cv.Pair
                            (cv.Pair (cv.Num 10)
                              (cv.Pair (cv_fst (cv_snd cv_p))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                    (cv.Pair (cv_fst (cv_fst cv0)) (cv.Num 0))))))
                            (cv_fst (cv_snd cv0))))
                        (cv.Num 0))
                      (cv.Pair
                        (cv.Pair (cv.Num 10)
                          (cv.Pair (cv_fst (cv_snd cv_p))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv_p)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_p))))
                                (cv.Pair (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))))))
                        (cv.Num 0))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_p))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_p))
              (let cv0 := cv_word_simp_push_out_if_aux (cv_fst (cv_snd cv_p));
              cv_if (cv_ispair cv0)
                (cv_if (cv_snd cv0)
                  (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd cv_p)))) (cv.Num 1))
                  (let cv1 := cv_word_simp_push_out_if_aux (cv_snd (cv_snd cv_p));
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_fst (cv_snd cv_p))) (cv.Pair cv_p (cv.Num 0)) (cv.Pair cv_p (cv.Num 1))))
            (let cv0 := cv_word_simp_push_out_if_aux (cv_snd cv_p);
            cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0))))
        (cv.Pair cv_p (cv.Num 0))))
    (cv.Pair cv_p (cv.Num 0))

/- HOL4: ∀cv_p. cv_word_simp_push_out_if cv_p = cv_fst (cv_word_simp_push_out_if_aux cv_p) -/
def cv_word_simp_push_out_if (cv_p : cv) : cv := cv_fst (cv_word_simp_push_out_if_aux cv_p)

/- HOL4: ∀cv_v.
    cv_word_simp_dest_Seq cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 25)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 24)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 19)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 17) (cv_snd cv_v))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 16) (cv_snd cv_v))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 14) (cv_snd cv_v))))
                  (cv$Pair (cv$Num 0)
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
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 11)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv$Num 10)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v)) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 7) (cv_snd cv_v)))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 2) (cv_snd cv_v))))
                  (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 0) (cv$Num 18)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_word_simp_dest_Seq (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 25)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 24)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 23)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
          (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 21)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
        (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 19)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 17) (cv_snd cv_v))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 16) (cv_snd cv_v))))
          (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 14) (cv_snd cv_v))))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 13)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 11)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 8)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 7) (cv_snd cv_v)))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 2) (cv_snd cv_v))))
            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 0) (cv.Num 18)) (cv.Pair (cv.Num 0) (cv.Num 0)))

/- HOL4: ∀cv_n cv_p.
    cv_word_simp_dest_Seq_Assign_Const cv_n cv_p =
    (let
       cv0 = cv_word_simp_dest_Seq cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv0))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv0))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv0))) (cv$Num 0)
                     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv0)))
                           (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0)
                              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv0))))) (cv$Num 0)
                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv0))) cv_n)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv_fst cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0))
                                    (cv$Num 0)))) (cv$Num 0)) (cv$Num 0))))) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_simp_dest_Seq_Assign_Const (cv_n : cv) (cv_p : cv) : cv :=
  let cv0 := cv_word_simp_dest_Seq cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv0))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv0))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv0))) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv0)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv0))))) (cv.Num 0)
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv0))))) (cv.Num 0)
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                      (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv0))) cv_n)
                        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))) (cv.Num 0))
                      (cv.Num 0))))
                (cv.Num 0))
              (cv.Num 0)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_simp_dest_If cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v)) (cv$Num 0)
                  (cv$Pair (cv$Num 1)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 0)) (cv$Num 0)))
      (cv$Num 0) -/
def cv_word_simp_dest_If (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v)) (cv.Num 0)
            (cv.Pair (cv.Num 1)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
          (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_p.
    cv_word_simp_dest_If_Eq_Imm cv_p =
    (let
       cv0 = cv_word_simp_dest_If cv_p
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv0))) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0))) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0))) (cv$Num 0)
                     (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0)) (cv$Num 0))))) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_simp_dest_If_Eq_Imm (cv_p : cv) : cv :=
  let cv0 := cv_word_simp_dest_If cv_p;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_snd cv0))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv0))) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0))) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) (cv.Num 0)
            (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0)))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_v0 cv_cs.
    cv_word_simp_const_fp_move_cs cv_v cv_v0 cv_cs =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_fst (cv_fst cv_v);
         cv1 =
           (let
              cv1 = cv_lookup (cv_snd (cv_fst cv_v)) cv_v0
            in
              cv_if (cv_ispair cv1) (cv_insert cv0 (cv_snd cv1) cv_cs) (cv_delete cv0 cv_cs))
       in
         cv_word_simp_const_fp_move_cs (cv_snd cv_v) cv_v0 cv1) cv_cs -/
def cv_word_simp_const_fp_move_cs (cv_v : cv) (cv_v0 : cv) (cv_cs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_fst (cv_fst cv_v);
    let cv1 :=
      let cv1 := cv_lookup (cv_snd (cv_fst cv_v)) cv_v0;
      cv_if (cv_ispair cv1) (cv_insert cv0 (cv_snd cv1) cv_cs) (cv_delete cv0 cv_cs);
    cv_word_simp_const_fp_move_cs (cv_snd cv_v) cv_v0 cv1)
    cv_cs

/- HOL4: ∀cv_v.
    cv_word_inst_three_to_two_reg cv_v =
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
                     (cv$Pair (cv$Num 9)
                        (cv$Pair
                           (cv$Pair (cv$Num 1)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Num 0))))
                           (cv$Pair (cv$Num 19)
                              (cv$Pair (cv_fst (cv_snd cv_v))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v))))))))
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
                           (cv$Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv$Pair (cv$Num 10)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                 (cv_word_inst_three_to_two_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (cv$Pair (cv$Num 9)
                        (cv$Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd cv_v)))
                           (cv_word_inst_three_to_two_reg (cv_snd (cv_snd cv_v)))))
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
                                                    (cv_word_inst_three_to_two_reg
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
                                              (cv_word_inst_three_to_two_reg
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
                  (cv$Pair (cv$Num 7) (cv_word_inst_three_to_two_reg (cv_snd cv_v)))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                           (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                              (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                              (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                                 (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                                       (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                         (cv$Num 0))))
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 8)
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                               (cv$Pair
                                                                  (cv_fst
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 7)
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv$Pair
                                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                                    (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 6)
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv$Pair
                                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 5)
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv$Pair
                                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))))
                                 (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                                    (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                                       (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 4)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                            (cv$Pair
                                                               (cv_fst
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 3)
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                         (cv$Pair
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair
                                             (cv$Pair (cv$Num 1)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                      (cv$Num 0))))
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 1)
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                       (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                                          (cv$Pair (cv$Num 9)
                                             (cv$Pair
                                                (cv$Pair (cv$Num 1)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                         (cv$Num 0))))
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 0)
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                               (cv$Pair
                                                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                  (cv_snd
                                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                          (cv$Num 0)))))
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv$Pair (cv$Num 2) (cv$Num 0))))
                  (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 18) (cv$Num 0)) -/
def cv_word_inst_three_to_two_reg : cv → cv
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
                (cv.Pair (cv.Num 9)
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
                    (cv.Pair (cv.Num 19)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v))))))))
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
                    (cv.Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_snd (cv_snd (cv_snd cv_v)))))
            else
              cv.Pair (cv.Num 10)
                (cv.Pair (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_word_inst_three_to_two_reg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                cv.Pair (cv.Num 9)
                  (cv.Pair (cv_word_inst_three_to_two_reg (cv_fst (cv_snd cv_v)))
                    (cv_word_inst_three_to_two_reg (cv_snd (cv_snd cv_v))))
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
                                    (cv_word_inst_three_to_two_reg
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
                                (cv_word_inst_three_to_two_reg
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
            else cv.Pair (cv.Num 7) (cv_word_inst_three_to_two_reg (cv_snd cv_v))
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
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                    (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 3)
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                    (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                      (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 9)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                        (cv.Num 0))))
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 8)
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv.Num 0))))
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 7)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv.Num 0))))
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 6)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv.Num 0))))
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 5)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))))
                        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 4)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 3)
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                            (cv.Pair (cv.Num 2)
                              (cv.Pair (cv.Num 2)
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv.Num 9)
                              (cv.Pair
                                (cv.Pair (cv.Num 1)
                                  (cv.Pair (cv.Num 0)
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                      (cv.Num 0))))
                                (cv.Pair (cv.Num 2)
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 1)
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                            (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv.Pair (cv.Num 9)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1)
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (cv.Num 0))))
                                  (cv.Pair (cv.Num 2)
                                    (cv.Pair (cv.Num 2)
                                      (cv.Pair (cv.Num 0)
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                              (cv.Num 0)))))
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv.Pair (cv.Num 2) (cv.Num 0))))
              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 18) (cv.Num 0)
  termination_by v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_b cv_prog.
    cv_word_inst_three_to_two_reg_prog cv_b cv_prog = cv_if cv_b (cv_word_inst_three_to_two_reg cv_prog) cv_prog -/
def cv_word_inst_three_to_two_reg_prog (cv_b : cv) (cv_prog : cv) : cv :=
  cv_if cv_b (cv_word_inst_three_to_two_reg cv_prog) cv_prog

/- HOL4: ∀cv_op cv_v cv_acc.
    cv_word_inst_pull_ops cv_op cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_v)))
         (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst cv_v)))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_fst cv_v)))
               (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_acc))
               (cv_if (cv_eq cv_op (cv_fst (cv_snd (cv_fst cv_v))))
                  (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) cv_acc))
                  (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_acc))))
            (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_acc)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
            (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_acc))
            (cv_if (cv_ispair (cv_fst cv_v)) (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_acc))
               (cv$Num 0)))) cv_acc -/
def cv_word_inst_pull_ops (cv_op : cv) (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_v)))
      (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_fst cv_v)))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_fst cv_v)))
          (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_acc))
          (cv_if (cv_eq cv_op (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv_APPEND (cv_snd (cv_snd (cv_fst cv_v))) cv_acc))
            (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_acc))))
        (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_acc)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
        (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_acc))
        (cv_if (cv_ispair (cv_fst cv_v)) (cv_word_inst_pull_ops cv_op (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_acc))
          (cv.Num 0))))
    cv_acc

/- HOL4: ∀cv_v.
    cv_word_inst_is_Lookup_CurrHeap cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_ispair (cv_snd cv_v)) (cv$Num 0)
               (cv_if (cv_lt (cv$Num 7) (cv_snd cv_v)) (cv$Num 0)
                  (cv_if (cv_lt (cv$Num 3) (cv_snd cv_v))
                     (cv_if (cv_lt (cv$Num 5) (cv_snd cv_v))
                        (cv_if (cv_lt (cv$Num 6) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)) (cv$Num 0)) (cv$Num 0))))
            (cv$Num 0)) (cv$Num 0)) -/
def cv_word_inst_is_Lookup_CurrHeap (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_ispair (cv_snd cv_v)) (cv.Num 0)
          (cv_if (cv_lt (cv.Num 7) (cv_snd cv_v)) (cv.Num 0)
            (cv_if (cv_lt (cv.Num 3) (cv_snd cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_snd cv_v)) (cv_if (cv_lt (cv.Num 6) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1))
                (cv.Num 0))
              (cv.Num 0))))
        (cv.Num 0))
      (cv.Num 0))

/- HOL4: ∀cv_v. cv_balanced_map_size cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_balanced_map_size (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_k cv_x cv_v0 cv_v.
    cv_balanced_map_balanceL cv_k cv_x cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv_mul (cv$Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
                        (let
                           cv1 =
                             cv$Pair
                               (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                           (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                           (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_fst cv1))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv$Num 2) (cv_fst (cv_fst cv1))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                               (cv$Pair
                                                  (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                     (cv$Pair
                                                        (cv_fst
                                                           (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                        (cv$Pair
                                                           (cv_fst
                                                              (cv_snd
                                                                 (cv_snd
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                           (cv$Pair
                                                              (cv_fst
                                                                 (cv_snd
                                                                    (cv_snd
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                              (cv_snd
                                                                 (cv_snd
                                                                    (cv_snd
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_fst (cv_snd cv1)))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair
                                                              (cv$Pair
                                                                 (cv_fst
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                                 (cv$Pair
                                                                    (cv_fst
                                                                       (cv_snd
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                                    (cv$Pair
                                                                       (cv_fst
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd (cv_snd (cv_fst cv0))))))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                               (cv$Pair
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv1)))
                                                        (cv_balanced_map_size
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                           (cv$Pair
                                                              (cv$Pair
                                                                 (cv_fst
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                                 (cv$Pair
                                                                    (cv_fst
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                                    (cv$Pair
                                                                       (cv_fst
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_fst
                                                                                   (cv_snd
                                                                                      (cv_snd (cv_snd (cv_fst cv0))))))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_fst
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_fst
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))))))
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_balanced_map_size
                                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                           (cv$Pair cv_k
                              (cv$Pair cv_x
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair
                                                (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                     (cv_if
                        (cv_lt (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                           (cv_mul (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_fst cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv$Pair
                                             (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                             (cv$Pair
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                (cv_snd
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                    (cv$Pair
                                       (cv_add (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                       (cv$Pair cv_k
                                          (cv$Pair cv_x
                                             (cv$Pair
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                (cv$Num 0)))))))))
                        (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_fst cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv_add
                                          (cv_add (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv_balanced_map_size
                                             (cv_fst
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair
                                                (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                    (cv$Pair
                                       (cv_add (cv$Num 1)
                                          (cv_balanced_map_size
                                             (cv_snd
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                                       (cv$Pair cv_k
                                          (cv$Pair cv_x
                                             (cv$Pair
                                                (cv_snd
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                (cv$Num 0)))))))))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv_mul (cv$Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
                        (let
                           cv1 =
                             cv$Pair
                               (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                           (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                               (cv$Num 0)
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_fst cv1))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv$Num 2) (cv_fst (cv_fst cv1))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                               (cv$Pair
                                                  (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                     (cv$Pair
                                                        (cv_fst
                                                           (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                        (cv$Pair
                                                           (cv_fst
                                                              (cv_snd
                                                                 (cv_snd
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                           (cv$Pair
                                                              (cv_fst
                                                                 (cv_snd
                                                                    (cv_snd
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                              (cv_snd
                                                                 (cv_snd
                                                                    (cv_snd
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_fst (cv_snd cv1)))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv$Num 0)
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                               (cv$Pair
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv1)))
                                                        (cv_balanced_map_size
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                           (cv$Pair
                                                              (cv$Pair
                                                                 (cv_fst
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                                 (cv$Pair
                                                                    (cv_fst
                                                                       (cv_snd
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                                    (cv$Pair
                                                                       (cv_fst
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_fst
                                                                                   (cv_snd
                                                                                      (cv_snd (cv_snd (cv_fst cv0))))))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_fst
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_fst
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))))))
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_balanced_map_size
                                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                           (cv$Pair cv_k
                              (cv$Pair cv_x
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair
                                                (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                                (cv$Num 0)))))
                                    (cv$Pair (cv_fst (cv_snd cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                              (cv$Pair
                                 (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                       (cv$Pair
                                          (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                          (cv$Pair
                                             (cv_fst
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                             (cv_snd
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                 (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv_mul (cv$Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
                        (let
                           cv1 =
                             cv$Pair (cv$Num 0)
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                     (cv$Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                           (cv_snd
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_fst cv1))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv$Num 2) (cv_fst (cv_fst cv1))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_fst (cv_snd cv1)))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair
                                                              (cv$Pair
                                                                 (cv_fst
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                                 (cv$Pair
                                                                    (cv_fst
                                                                       (cv_snd
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                                    (cv$Pair
                                                                       (cv_fst
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd (cv_snd (cv_fst cv0))))))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))
                                                                          (cv_snd
                                                                             (cv_snd
                                                                                (cv_snd
                                                                                   (cv_snd
                                                                                      (cv_snd
                                                                                         (cv_snd
                                                                                            (cv_snd
                                                                                               (cv_snd (cv_fst cv0)))))))))))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                               (cv$Pair
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv1)))
                                                        (cv_balanced_map_size
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                           (cv$Pair (cv$Num 0)
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_balanced_map_size
                                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                           (cv$Pair cv_k
                              (cv$Pair cv_x
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0))))))))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_lt (cv_mul (cv$Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
                        (let
                           cv1 = cv$Pair (cv$Num 0) (cv$Num 0)
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_ispair (cv_fst cv1))
                                (cv_if (cv_ispair (cv_snd cv1))
                                   (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv$Num 2) (cv_fst (cv_fst cv1))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_fst (cv_snd cv1)))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv$Num 0)
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                                      (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv1)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                                               (cv$Pair
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv1)))
                                                        (cv_balanced_map_size
                                                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                           (cv$Pair (cv$Num 0)
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                                                  (cv$Pair
                                                     (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                                                        (cv_balanced_map_size
                                                           (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                                     (cv$Pair cv_k
                                                        (cv$Pair cv_x
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                                              (cv$Pair (cv_fst (cv_snd cv0))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                                       (cv$Pair
                                                                          (cv_fst
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                                          (cv_snd
                                                                             (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                        (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                           (cv$Pair cv_k
                              (cv$Pair cv_x
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                             (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                    (cv$Pair (cv_fst (cv_snd cv0))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair cv_k
                           (cv$Pair cv_x
                              (cv$Pair
                                 (cv$Pair (cv_fst (cv_fst cv0))
                                    (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Num 0))))))))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                  (cv$Pair cv_k
                     (cv$Pair cv_x
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv_fst (cv_snd cv0))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))
               (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0))))))) (cv$Num 0)) -/
def cv_balanced_map_balanceL (cv_k : cv) (cv_x : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv_mul (cv.Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
              (let cv1 :=
                cv.Pair
                  (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))));
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_fst cv1))
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv.Num 2) (cv_fst (cv_fst cv1))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0))) (cv_fst (cv_snd cv1)))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv.Pair
                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                            (cv.Pair
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv1)))
                                  (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                        (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv.Pair
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                                  (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                (cv.Pair cv_k
                  (cv.Pair cv_x
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
            (cv_if
              (cv_lt (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                (cv_mul (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
              (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_fst cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                        (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                      (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                        (cv.Pair cv_k
                          (cv.Pair cv_x
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv.Num 0)))))))))
              (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_fst cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                    (cv.Pair
                      (cv.Pair
                        (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                          (cv_balanced_map_size
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                      (cv.Pair
                        (cv_add (cv.Num 1)
                          (cv_balanced_map_size
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))
                        (cv.Pair cv_k
                          (cv.Pair cv_x
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                              (cv.Num 0)))))))))))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv_mul (cv.Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
              (let cv1 :=
                cv.Pair
                  (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                  (cv.Num 0);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_fst cv1))
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv.Num 2) (cv_fst (cv_fst cv1))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0))) (cv_fst (cv_snd cv1)))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                            (cv.Pair
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv1)))
                                  (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                        (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv.Pair
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                                  (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                (cv.Pair cv_k
                  (cv.Pair cv_x
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                              (cv.Num 0)))))
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                      (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                    (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv_mul (cv.Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
              (let cv1 :=
                cv.Pair (cv.Num 0)
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))));
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_fst cv1))
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv.Num 2) (cv_fst (cv_fst cv1))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0))) (cv_fst (cv_snd cv1)))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                          (cv.Pair
                                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                            (cv.Pair
                                              (cv_fst
                                                (cv_snd
                                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                              (cv_snd
                                                (cv_snd
                                                  (cv_snd
                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                            (cv.Pair
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv1)))
                                  (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                                  (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                (cv.Pair cv_k
                  (cv.Pair cv_x
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))))))))))
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))
                  (cv.Pair
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
          (cv_if (cv_ispair (cv_snd cv0))
            (cv_if (cv_lt (cv_mul (cv.Num 3) (cv_fst (cv_snd cv0))) (cv_fst (cv_fst cv0)))
              (let cv1 := cv.Pair (cv.Num 0) (cv.Num 0);
              cv_if (cv_ispair cv1)
                (cv_if (cv_ispair (cv_fst cv1))
                  (cv_if (cv_ispair (cv_snd cv1))
                    (cv_if (cv_lt (cv_fst (cv_snd cv1)) (cv_mul (cv.Num 2) (cv_fst (cv_fst cv1))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0))) (cv_fst (cv_snd cv1)))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv.Num 0)
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                      (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv1)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv1))))
                            (cv.Pair
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv1)))
                                  (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))))
                              (cv.Pair
                                (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                                  (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))))
                                (cv.Pair cv_k
                                  (cv.Pair cv_x
                                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv1)))))
                                      (cv.Pair (cv_fst (cv_snd cv0))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                (cv.Pair cv_k
                  (cv.Pair cv_x
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                      (cv.Pair (cv_fst (cv_snd cv0))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair cv_k
                (cv.Pair cv_x
                  (cv.Pair
                    (cv.Pair (cv_fst (cv_fst cv0))
                      (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0)))) (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Num 0))))))))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
          (cv.Pair cv_k
            (cv.Pair cv_x
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv_fst (cv_snd cv0))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))
        (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))))))
    (cv.Num 0)

/- HOL4: ∀cv_k cv_x cv_v0 cv_v.
    cv_balanced_map_balanceR cv_k cv_x cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_lt (cv_mul (cv$Num 3) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                  (let
                     cv1 =
                       cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_ispair (cv_fst cv1))
                          (cv_if (cv_ispair (cv_snd cv1))
                             (cv_if (cv_lt (cv_fst (cv_fst cv1)) (cv_mul (cv$Num 2) (cv_fst (cv_snd cv1))))
                                (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                         (cv$Pair
                                            (cv$Pair
                                               (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_fst cv1)))
                                               (cv$Pair cv_k
                                                  (cv$Pair cv_x
                                                     (cv$Pair
                                                        (cv$Pair (cv_fst (cv_fst cv0))
                                                           (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                                 (cv$Pair
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                                   (cv$Pair (cv_fst (cv_snd (cv_fst cv1)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv1))))
                                         (cv$Pair
                                            (cv$Pair
                                               (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0)))
                                                  (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))
                                               (cv$Pair cv_k
                                                  (cv$Pair cv_x
                                                     (cv$Pair
                                                        (cv$Pair (cv_fst (cv_fst cv0))
                                                           (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                                                 (cv$Pair
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))))
                                            (cv$Pair
                                               (cv_add (cv_add (cv$Num 1) (cv_fst (cv_snd cv1)))
                                                  (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                     (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))
                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                  (cv$Pair (cv_add (cv_add (cv$Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                     (cv$Pair cv_k
                        (cv$Pair cv_x
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_fst cv0))
                                 (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                              (cv$Pair (cv_fst (cv_snd cv0))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
               (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_fst cv0)))
                  (cv$Pair cv_k
                     (cv$Pair cv_x
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_fst cv0))
                              (cv$Pair (cv_fst (cv_snd (cv_fst cv0)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0))))))))) (cv$Num 0))))))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                     (cv_if
                        (cv_lt (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                           (cv_mul (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                        (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv_add (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                       (cv$Pair cv_k
                                          (cv$Pair cv_x
                                             (cv$Pair (cv$Num 0)
                                                (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                          (cv$Pair
                                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                             (cv$Pair
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                                (cv_snd
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                        (cv$Pair (cv_add (cv$Num 1) (cv_fst (cv_snd cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv_add (cv$Num 1)
                                          (cv_balanced_map_size
                                             (cv_fst
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
                                       (cv$Pair cv_k
                                          (cv$Pair cv_x
                                             (cv$Pair (cv$Num 0)
                                                (cv_fst
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))
                                    (cv$Pair
                                       (cv_add
                                          (cv_add (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                          (cv_balanced_map_size
                                             (cv_snd
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                             (cv$Pair
                                                (cv_snd
                                                   (cv_snd
                                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                                   (cv$Pair
                                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                                      (cv$Pair
                                                         (cv_fst
                                                            (cv_snd
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                                         (cv$Pair
                                                            (cv_fst
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                                            (cv_snd
                                                               (cv_snd
                                                                  (cv_snd
                                                                     (cv_snd
                                                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                     (cv$Pair (cv$Num 3)
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                              (cv$Pair
                                 (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0)))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                       (cv$Pair
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                          (cv$Pair
                                             (cv_fst
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                             (cv_snd
                                                (cv_snd
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair cv_k
                           (cv$Pair cv_x
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv_fst (cv_snd cv0))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))))
               (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_x (cv$Pair (cv$Num 0) (cv$Num 0))))))) (cv$Num 0)) -/
def cv_balanced_map_balanceR (cv_k : cv) (cv_x : cv) (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_lt (cv_mul (cv.Num 3) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
          (let cv1 :=
            cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))));
          cv_if (cv_ispair cv1)
            (cv_if (cv_ispair (cv_fst cv1))
              (cv_if (cv_ispair (cv_snd cv1))
                (cv_if (cv_lt (cv_fst (cv_fst cv1)) (cv_mul (cv.Num 2) (cv_fst (cv_snd cv1))))
                  (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                        (cv.Pair
                          (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_fst cv1)))
                            (cv.Pair cv_k
                              (cv.Pair cv_x
                                (cv.Pair
                                  (cv.Pair (cv_fst (cv_fst cv0))
                                    (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                  (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv1)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv1))))
                        (cv.Pair
                          (cv.Pair
                            (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0)))
                              (cv_balanced_map_size (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))
                            (cv.Pair cv_k
                              (cv.Pair cv_x
                                (cv.Pair
                                  (cv.Pair (cv_fst (cv_fst cv0))
                                    (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))))
                          (cv.Pair
                            (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd cv1)))
                              (cv_balanced_map_size (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv1)))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Pair (cv_add (cv_add (cv.Num 1) (cv_fst (cv_fst cv0))) (cv_fst (cv_snd cv0)))
            (cv.Pair cv_k
              (cv.Pair cv_x
                (cv.Pair
                  (cv.Pair (cv_fst (cv_fst cv0))
                    (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                  (cv.Pair (cv_fst (cv_snd cv0))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))
        (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_fst cv0)))
          (cv.Pair cv_k
            (cv.Pair cv_x
              (cv.Pair
                (cv.Pair (cv_fst (cv_fst cv0))
                  (cv.Pair (cv_fst (cv_snd (cv_fst cv0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv0))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv0)))))))))
                (cv.Num 0))))))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
            (cv_if
              (cv_lt (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                (cv_mul (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
              (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                    (cv.Pair
                      (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                        (cv.Pair cv_k
                          (cv.Pair cv_x
                            (cv.Pair (cv.Num 0)
                              (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                              (cv_snd
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
              (cv.Pair (cv_add (cv.Num 1) (cv_fst (cv_snd cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                    (cv.Pair
                      (cv.Pair
                        (cv_add (cv.Num 1)
                          (cv_balanced_map_size
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
                        (cv.Pair cv_k
                          (cv.Pair cv_x
                            (cv.Pair (cv.Num 0)
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))
                      (cv.Pair
                        (cv_add (cv_add (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                          (cv_balanced_map_size
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                                    (cv.Pair
                                      (cv_fst
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))))))))))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
            (cv.Pair (cv.Num 3)
              (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))))))))))))
            (cv.Pair (cv.Num 2)
              (cv.Pair cv_k
                (cv.Pair cv_x
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv_fst (cv_snd cv0))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))))
        (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_x (cv.Pair (cv.Num 0) (cv.Num 0)))))))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v.
    cv_word_cse_listCmp cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_eq (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                  (cv_word_cse_listCmp (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
                  (cv_if (cv_lt (cv_fst (cv_snd cv0)) (cv_fst (cv_fst cv0))) (cv$Num 2) (cv$Num 0))) (cv$Num 2))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Num 0) (cv$Num 1))) (cv$Num 0)) -/
def cv_word_cse_listCmp (cv_v0 : cv) (cv_v : cv) : cv :=
  let cv0 := cv.Pair cv_v0 cv_v;
  cv_if (cv_ispair cv0)
    (cv_if (cv_ispair (cv_fst cv0))
      (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_eq (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
          (cv_word_cse_listCmp (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0)))
          (cv_if (cv_lt (cv_fst (cv_snd cv0)) (cv_fst (cv_fst cv0))) (cv.Num 2) (cv.Num 0)))
        (cv.Num 2))
      (cv_if (cv_ispair (cv_snd cv0)) (cv.Num 0) (cv.Num 1)))
    (cv.Num 0)

/- HOL4: ∀cv_v0 cv_v cv_k.
    cv_insert_listCmp cv_k cv_v cv_v0 =
    cv_if (cv_ispair cv_v0)
      (let
         cv0 = cv_word_cse_listCmp cv_k (cv_fst (cv_snd cv_v0))
       in
         cv_if (cv_lt (cv$Num 0) cv0)
           (cv_if (cv_lt (cv$Num 1) cv0)
              (cv_balanced_map_balanceR (cv_fst (cv_snd cv_v0)) (cv_fst (cv_snd (cv_snd cv_v0)))
                 (cv_fst (cv_snd (cv_snd (cv_snd cv_v0))))
                 (cv_insert_listCmp cv_k cv_v (cv_snd (cv_snd (cv_snd (cv_snd cv_v0))))))
              (cv$Pair (cv_fst cv_v0)
                 (cv$Pair cv_k
                    (cv$Pair cv_v
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v0)))))))))
           (cv_balanced_map_balanceL (cv_fst (cv_snd cv_v0)) (cv_fst (cv_snd (cv_snd cv_v0)))
              (cv_insert_listCmp cv_k cv_v (cv_fst (cv_snd (cv_snd (cv_snd cv_v0)))))
              (cv_snd (cv_snd (cv_snd (cv_snd cv_v0))))))
      (cv$Pair (cv$Num 1) (cv$Pair cv_k (cv$Pair cv_v (cv$Pair (cv$Num 0) (cv$Num 0))))) -/
def cv_insert_listCmp (cv_k : cv) (cv_v : cv) (cv_v0 : cv) : cv :=
  cv_if (cv_ispair cv_v0)
    (let cv0 := cv_word_cse_listCmp cv_k (cv_fst (cv_snd cv_v0));
    cv_if (cv_lt (cv.Num 0) cv0)
      (cv_if (cv_lt (cv.Num 1) cv0)
        (cv_balanced_map_balanceR (cv_fst (cv_snd cv_v0)) (cv_fst (cv_snd (cv_snd cv_v0)))
          (cv_fst (cv_snd (cv_snd (cv_snd cv_v0))))
          (cv_insert_listCmp cv_k cv_v (cv_snd (cv_snd (cv_snd (cv_snd cv_v0))))))
        (cv.Pair (cv_fst cv_v0)
          (cv.Pair cv_k
            (cv.Pair cv_v
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v0)))))))))
      (cv_balanced_map_balanceL (cv_fst (cv_snd cv_v0)) (cv_fst (cv_snd (cv_snd cv_v0)))
        (cv_insert_listCmp cv_k cv_v (cv_fst (cv_snd (cv_snd (cv_snd cv_v0)))))
        (cv_snd (cv_snd (cv_snd (cv_snd cv_v0))))))
    (cv.Pair (cv.Num 1) (cv.Pair cv_k (cv.Pair cv_v (cv.Pair (cv.Num 0) (cv.Num 0)))))

/- HOL4: ∀cv_k cv_v.
    cv_lookup_listCmp cv_k cv_v =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_word_cse_listCmp cv_k (cv_fst (cv_snd cv_v))
       in
         cv_if (cv_lt (cv$Num 0) cv0)
           (cv_if (cv_lt (cv$Num 1) cv0) (cv_lookup_listCmp cv_k (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
           (cv_lookup_listCmp cv_k (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) -/
def cv_lookup_listCmp (cv_k : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_word_cse_listCmp cv_k (cv_fst (cv_snd cv_v));
    cv_if (cv_lt (cv.Num 0) cv0)
      (cv_if (cv_lt (cv.Num 1) cv0) (cv_lookup_listCmp cv_k (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
      (cv_lookup_listCmp cv_k (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
    (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_v =
    cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_word_cse_recordtype.knowledge.seldef.instrs_mem (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_cse_recordtype.knowledge.seldef.to_latest cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_word_cse_recordtype.knowledge.seldef.to_latest (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_data cv_r cv_i cv_x.
    cv_word_cse_add_to_data_aux cv_data cv_r cv_i cv_x =
    (let
       cv0 = cv_lookup_listCmp cv_i (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_data)
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 =
              cv_misc_lookup_any (cv_snd cv0) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv_data) (cv_snd cv0)
          in
            cv_if (cv_sub (cv$Num 1) (cv_mod cv_r (cv$Num 2)))
              (cv$Pair cv_data (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_r cv1) (cv$Num 0)))))
              (cv$Pair
                 (cv_if (cv_ispair cv_data)
                    (cv$Pair
                       (cv_insert cv_r (cv_snd cv0)
                          (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                             (cv$Pair (cv_fst cv_data)
                                (cv$Pair (cv_fst (cv_snd cv_data))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                       (cv$Pair
                          (cv_insert (cv_snd cv0) cv_r
                             (cv_word_cse_recordtype.knowledge.seldef.to_latest
                                (cv$Pair (cv_fst cv_data)
                                   (cv$Pair (cv_fst (cv_snd cv_data))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_r cv1) (cv$Num 0))))))
         (cv_if (cv_sub (cv$Num 1) (cv_mod cv_r (cv$Num 2))) (cv$Pair cv_data cv_x)
            (cv$Pair
               (cv_if (cv_ispair cv_data)
                  (cv$Pair
                     (cv_insert cv_r cv_r
                        (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                           (cv$Pair (cv_fst cv_data)
                              (cv$Pair (cv_fst (cv_snd cv_data))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                     (cv$Pair
                        (cv_insert cv_r cv_r
                           (cv_word_cse_recordtype.knowledge.seldef.to_latest
                              (cv$Pair (cv_fst cv_data)
                                 (cv$Pair (cv_fst (cv_snd cv_data))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                           (cv$Pair
                              (cv_insert_listCmp cv_i cv_r
                                 (cv_word_cse_recordtype.knowledge.seldef.instrs_mem
                                    (cv$Pair (cv_fst cv_data)
                                       (cv$Pair (cv_fst (cv_snd cv_data))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0)) cv_x))) -/
def cv_word_cse_add_to_data_aux (cv_data : cv) (cv_r : cv) (cv_i : cv) (cv_x : cv) : cv :=
  let cv0 := cv_lookup_listCmp cv_i (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_data);
  cv_if (cv_ispair cv0)
    (let cv1 :=
      cv_misc_lookup_any (cv_snd cv0) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv_data) (cv_snd cv0);
    cv_if (cv_sub (cv.Num 1) (cv_mod cv_r (cv.Num 2)))
      (cv.Pair cv_data (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_r cv1) (cv.Num 0)))))
      (cv.Pair
        (cv_if (cv_ispair cv_data)
          (cv.Pair
            (cv_insert cv_r (cv_snd cv0)
              (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair
              (cv_insert (cv_snd cv0) cv_r
                (cv_word_cse_recordtype.knowledge.seldef.to_latest
                  (cv.Pair (cv_fst cv_data)
                    (cv.Pair (cv_fst (cv_snd cv_data))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
          (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_r cv1) (cv.Num 0))))))
    (cv_if (cv_sub (cv.Num 1) (cv_mod cv_r (cv.Num 2))) (cv.Pair cv_data cv_x)
      (cv.Pair
        (cv_if (cv_ispair cv_data)
          (cv.Pair
            (cv_insert cv_r cv_r
              (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair
              (cv_insert cv_r cv_r
                (cv_word_cse_recordtype.knowledge.seldef.to_latest
                  (cv.Pair (cv_fst cv_data)
                    (cv.Pair (cv_fst (cv_snd cv_data))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                (cv.Pair
                  (cv_insert_listCmp cv_i cv_r
                    (cv_word_cse_recordtype.knowledge.seldef.instrs_mem
                      (cv.Pair (cv_fst cv_data)
                        (cv.Pair (cv_fst (cv_snd cv_data))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
          (cv.Num 0))
        cv_x))

/- HOL4: ∀cv_v.
    cv_word_cse_arithOpToNum cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v)
      (cv_if (cv_lt (cv$Num 2) cv_v) (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Num 39) (cv$Num 38)) (cv$Num 37))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 36) (cv$Num 35)) -/
def cv_word_cse_arithOpToNum (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Num 39) (cv.Num 38)) (cv.Num 37))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 36) (cv.Num 35))

/- HOL4: ∀cv_i.
    cv_word_cse_intToNum cv_i =
    cv_if (cv_int_lt cv_i (cv$Num 0)) (cv_sub (cv_mul (cv$Num 2) (cv_abs (cv_int_neg cv_i))) (cv$Num 1))
      (cv_mul (cv$Num 2) (cv_abs cv_i)) -/
def cv_word_cse_intToNum (cv_i : cv) : cv :=
  cv_if (cv_int_lt cv_i (cv.Num 0)) (cv_sub (cv_mul (cv.Num 2) (cv_abs (cv_int_neg cv_i))) (cv.Num 1))
    (cv_mul (cv.Num 2) (cv_abs cv_i))

/- HOL4: ∀cv_v.
    cv_word_cse_regImmToNumList cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
      (cv$Pair (cv$Num 34) (cv$Pair (cv_word_cse_intToNum (cv_snd cv_v)) (cv$Num 0)))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 33) (cv$Pair (cv_add (cv_snd cv_v) (cv$Num 100)) (cv$Num 0))) (cv$Num 0)) -/
def cv_word_cse_regImmToNumList (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 34) (cv.Pair (cv_word_cse_intToNum (cv_snd cv_v)) (cv.Num 0)))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 33) (cv.Pair (cv_add (cv_snd cv_v) (cv.Num 100)) (cv.Num 0))) (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_word_cse_shiftToNum cv_v =
    cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 43) (cv$Num 42))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 41) (cv$Num 40)) -/
def cv_word_cse_shiftToNum (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 1) cv_v) (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 43) (cv.Num 42))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 41) (cv.Num 40))

/- HOL4: ∀cv_v.
    cv_word_cse_arithToNumList cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv$Num 49)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0))))
               (cv$Pair (cv$Num 48)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0)))))
            (cv$Pair (cv$Num 32)
               (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv$Pair (cv$Num 31)
               (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0))))
            (cv$Pair (cv$Num 30)
               (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair (cv$Num 27)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 100))
                        (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 100)) (cv$Num 0)))))
               (cv$Pair (cv$Num 26)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0)))))
            (cv$Pair (cv$Num 29)
               (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                  (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_APPEND
               (cv$Pair (cv$Num 28)
                  (cv$Pair (cv_word_cse_shiftToNum (cv_fst (cv_snd cv_v)))
                     (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0))))
               (cv_word_cse_regImmToNumList (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_ispair cv_v)
               (cv_APPEND
                  (cv$Pair (cv$Num 25)
                     (cv$Pair (cv_word_cse_arithOpToNum (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 100)) (cv$Num 0))))
                  (cv_word_cse_regImmToNumList (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))) -/
def cv_word_cse_arithToNumList (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv.Num 49)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0))))
          (cv.Pair (cv.Num 48)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0)))))
        (cv.Pair (cv.Num 32)
          (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv.Pair (cv.Num 31)
          (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0))))
        (cv.Pair (cv.Num 30)
          (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv.Pair (cv.Num 27)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100))
              (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 100))
                (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 100)) (cv.Num 0)))))
          (cv.Pair (cv.Num 26)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0)))))
        (cv.Pair (cv.Num 29)
          (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
            (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_APPEND
          (cv.Pair (cv.Num 28)
            (cv.Pair (cv_word_cse_shiftToNum (cv_fst (cv_snd cv_v)))
              (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0))))
          (cv_word_cse_regImmToNumList (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_ispair cv_v)
          (cv_APPEND
            (cv.Pair (cv.Num 25)
              (cv.Pair (cv_word_cse_arithOpToNum (cv_fst (cv_snd cv_v)))
                (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 100)) (cv.Num 0))))
            (cv_word_cse_regImmToNumList (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_word_cse_fpToNumList cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
               (cv$Pair (cv$Num 20) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0)))
               (cv$Pair (cv$Num 19) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
               (cv$Pair (cv$Num 18)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))
               (cv$Pair (cv$Num 17)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
               (cv$Pair (cv$Num 16) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0)))
               (cv$Pair (cv$Num 15)
                  (cv$Pair (cv_add (cv_fst (cv_snd cv_v)) (cv$Num 100))
                     (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                        (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv$Num 14)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))
               (cv$Pair (cv$Num 13)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv$Pair (cv$Num 12)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))
               (cv$Pair (cv$Num 11)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv$Pair (cv$Num 10) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0)))
               (cv$Pair (cv$Num 9) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0)))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv$Pair (cv$Num 8) (cv$Pair (cv_add (cv_snd (cv_snd cv_v)) (cv$Num 100)) (cv$Num 0)))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0)))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                     (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0))))
               (cv_if (cv_ispair cv_v)
                  (cv$Pair (cv$Num 5)
                     (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 100))
                        (cv$Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 100)) (cv$Num 0)))) (cv$Num 0))))) -/
def cv_word_cse_fpToNumList (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
          (cv.Pair (cv.Num 20) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0)))
          (cv.Pair (cv.Num 19) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0))))
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v))
          (cv.Pair (cv.Num 18)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))
          (cv.Pair (cv.Num 17)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
          (cv.Pair (cv.Num 16) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0)))
          (cv.Pair (cv.Num 15)
            (cv.Pair (cv_add (cv_fst (cv_snd cv_v)) (cv.Num 100))
              (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
                (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv.Num 14)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))
          (cv.Pair (cv.Num 13)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0)))))))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv.Pair (cv.Num 12)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))
          (cv.Pair (cv.Num 11)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv.Pair (cv.Num 10) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0)))
          (cv.Pair (cv.Num 9) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0)))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 8) (cv.Pair (cv_add (cv_snd (cv_snd cv_v)) (cv.Num 100)) (cv.Num 0)))
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0)))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
              (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))
          (cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 5)
              (cv.Pair (cv_add (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 100))
                (cv.Pair (cv_add (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 100)) (cv.Num 0))))
            (cv.Num 0)))))

/- HOL4: ∀cv_v.
    cv_word_cse_instToNumList cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv_word_cse_fpToNumList (cv_snd cv_v)))
            (cv$Pair (cv$Num 1) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 3) (cv_word_cse_arithToNumList (cv_snd cv_v)))
            (cv$Pair (cv$Num 2) (cv$Pair (cv_word_cse_intToNum (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
      (cv$Pair (cv$Num 1) (cv$Num 0)) -/
def cv_word_cse_instToNumList (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 4) (cv_word_cse_fpToNumList (cv_snd cv_v)))
        (cv.Pair (cv.Num 1) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Pair (cv.Num 3) (cv_word_cse_arithToNumList (cv_snd cv_v)))
        (cv.Pair (cv.Num 2) (cv.Pair (cv_word_cse_intToNum (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
    (cv.Pair (cv.Num 1) (cv.Num 0))

/- HOL4: ∀cv_data cv_r cv_adjusted cv_x.
    cv_word_cse_add_to_data cv_data cv_r cv_adjusted cv_x =
    (let
       cv0 = cv_word_cse_instToNumList cv_adjusted
     in
       cv_word_cse_add_to_data_aux cv_data cv_r cv0 (cv$Pair (cv$Num 2) cv_x)) -/
def cv_word_cse_add_to_data (cv_data : cv) (cv_r : cv) (cv_adjusted : cv) (cv_x : cv) : cv :=
  let cv0 := cv_word_cse_instToNumList cv_adjusted;
  cv_word_cse_add_to_data_aux cv_data cv_r cv0 (cv.Pair (cv.Num 2) cv_x)

/- HOL4: ∀cv_data cv_r cv_w.
    cv_word_cse_add_to_data_const cv_data cv_r cv_w =
    (let
       cv0 = cv_word_cse_instToNumList (cv$Pair (cv$Num 1) (cv$Pair cv_r cv_w));
       cv1 = cv_lookup_listCmp cv0 (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_data)
     in
       cv_if (cv_ispair cv1)
         (cv$Pair
            (cv_if (cv_ispair cv_data)
               (cv$Pair
                  (cv_insert cv_r (cv_snd cv1)
                     (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                        (cv$Pair (cv_fst cv_data)
                           (cv$Pair (cv_fst (cv_snd cv_data))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                  (cv$Pair
                     (cv_insert (cv_snd cv1) cv_r
                        (cv_word_cse_recordtype.knowledge.seldef.to_latest
                           (cv$Pair (cv_fst cv_data)
                              (cv$Pair (cv_fst (cv_snd cv_data))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
               (cv$Num 0)) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair cv_r cv_w))))
         (cv$Pair
            (cv_if (cv_ispair cv_data)
               (cv$Pair
                  (cv_insert cv_r cv_r
                     (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                        (cv$Pair (cv_fst cv_data)
                           (cv$Pair (cv_fst (cv_snd cv_data))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                  (cv$Pair
                     (cv_insert cv_r cv_r
                        (cv_word_cse_recordtype.knowledge.seldef.to_latest
                           (cv$Pair (cv_fst cv_data)
                              (cv$Pair (cv_fst (cv_snd cv_data))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv$Pair
                           (cv_insert_listCmp cv0 cv_r
                              (cv_word_cse_recordtype.knowledge.seldef.instrs_mem
                                 (cv$Pair (cv_fst cv_data)
                                    (cv$Pair (cv_fst (cv_snd cv_data))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
            (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair cv_r cv_w))))) -/
def cv_word_cse_add_to_data_const (cv_data : cv) (cv_r : cv) (cv_w : cv) : cv :=
  let cv0 := cv_word_cse_instToNumList (cv.Pair (cv.Num 1) (cv.Pair cv_r cv_w));
  let cv1 := cv_lookup_listCmp cv0 (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_data);
  cv_if (cv_ispair cv1)
    (cv.Pair
      (cv_if (cv_ispair cv_data)
        (cv.Pair
          (cv_insert cv_r (cv_snd cv1)
            (cv_word_cse_recordtype.knowledge.seldef.to_canonical
              (cv.Pair (cv_fst cv_data)
                (cv.Pair (cv_fst (cv_snd cv_data))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
          (cv.Pair
            (cv_insert (cv_snd cv1) cv_r
              (cv_word_cse_recordtype.knowledge.seldef.to_latest
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
        (cv.Num 0))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair cv_r cv_w))))
    (cv.Pair
      (cv_if (cv_ispair cv_data)
        (cv.Pair
          (cv_insert cv_r cv_r
            (cv_word_cse_recordtype.knowledge.seldef.to_canonical
              (cv.Pair (cv_fst cv_data)
                (cv.Pair (cv_fst (cv_snd cv_data))
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                      (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
          (cv.Pair
            (cv_insert cv_r cv_r
              (cv_word_cse_recordtype.knowledge.seldef.to_latest
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
              (cv.Pair
                (cv_insert_listCmp cv0 cv_r
                  (cv_word_cse_recordtype.knowledge.seldef.instrs_mem
                    (cv.Pair (cv_fst cv_data)
                      (cv.Pair (cv_fst (cv_snd cv_data))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
        (cv.Num 0))
      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair cv_r cv_w))))

/- HOL4: ∀cv_v.
    cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_word_cse_recordtype.knowledge.seldef.loads_mem (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)

/- HOL4: ∀cv_data cv_r cv_i cv_x.
    cv_word_cse_add_to_load_aux cv_data cv_r cv_i cv_x =
    (let
       cv0 = cv_lookup_listCmp cv_i (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_data)
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 =
              cv_misc_lookup_any (cv_snd cv0) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv_data) (cv_snd cv0)
          in
            cv_if (cv_sub (cv$Num 1) (cv_mod cv_r (cv$Num 2)))
              (cv$Pair cv_data (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_r cv1) (cv$Num 0)))))
              (cv$Pair
                 (cv_if (cv_ispair cv_data)
                    (cv$Pair
                       (cv_insert cv_r (cv_snd cv0)
                          (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                             (cv$Pair (cv_fst cv_data)
                                (cv$Pair (cv_fst (cv_snd cv_data))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                       (cv$Pair
                          (cv_insert (cv_snd cv0) cv_r
                             (cv_word_cse_recordtype.knowledge.seldef.to_latest
                                (cv$Pair (cv_fst cv_data)
                                   (cv$Pair (cv_fst (cv_snd cv_data))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
                 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_r cv1) (cv$Num 0))))))
         (cv_if (cv_sub (cv$Num 1) (cv_mod cv_r (cv$Num 2))) (cv$Pair cv_data cv_x)
            (cv$Pair
               (cv_if (cv_ispair cv_data)
                  (cv$Pair
                     (cv_insert cv_r cv_r
                        (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                           (cv$Pair (cv_fst cv_data)
                              (cv$Pair (cv_fst (cv_snd cv_data))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                     (cv$Pair
                        (cv_insert cv_r cv_r
                           (cv_word_cse_recordtype.knowledge.seldef.to_latest
                              (cv$Pair (cv_fst cv_data)
                                 (cv$Pair (cv_fst (cv_snd cv_data))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                              (cv_insert_listCmp cv_i cv_r
                                 (cv_word_cse_recordtype.knowledge.seldef.loads_mem
                                    (cv$Pair (cv_fst cv_data)
                                       (cv$Pair (cv_fst (cv_snd cv_data))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))))))))) (cv$Num 0)) cv_x))) -/
def cv_word_cse_add_to_load_aux (cv_data : cv) (cv_r : cv) (cv_i : cv) (cv_x : cv) : cv :=
  let cv0 := cv_lookup_listCmp cv_i (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_data);
  cv_if (cv_ispair cv0)
    (let cv1 :=
      cv_misc_lookup_any (cv_snd cv0) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv_data) (cv_snd cv0);
    cv_if (cv_sub (cv.Num 1) (cv_mod cv_r (cv.Num 2)))
      (cv.Pair cv_data (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_r cv1) (cv.Num 0)))))
      (cv.Pair
        (cv_if (cv_ispair cv_data)
          (cv.Pair
            (cv_insert cv_r (cv_snd cv0)
              (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair
              (cv_insert (cv_snd cv0) cv_r
                (cv_word_cse_recordtype.knowledge.seldef.to_latest
                  (cv.Pair (cv_fst cv_data)
                    (cv.Pair (cv_fst (cv_snd cv_data))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
          (cv.Num 0))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_r cv1) (cv.Num 0))))))
    (cv_if (cv_sub (cv.Num 1) (cv_mod cv_r (cv.Num 2))) (cv.Pair cv_data cv_x)
      (cv.Pair
        (cv_if (cv_ispair cv_data)
          (cv.Pair
            (cv_insert cv_r cv_r
              (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv.Pair
              (cv_insert cv_r cv_r
                (cv_word_cse_recordtype.knowledge.seldef.to_latest
                  (cv.Pair (cv_fst cv_data)
                    (cv.Pair (cv_fst (cv_snd cv_data))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                  (cv_insert_listCmp cv_i cv_r
                    (cv_word_cse_recordtype.knowledge.seldef.loads_mem
                      (cv.Pair (cv_fst cv_data)
                        (cv.Pair (cv_fst (cv_snd cv_data))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))))))
          (cv.Num 0))
        cv_x))

/- HOL4: ∀cv_v.
    cv_word_cse_arithReads cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))
            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))) (cv$Num 0)))
            (cv_if (cv_ispair cv_v)
               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0)))) -/
def cv_word_cse_arithReads (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
            (cv.Num 0)))
        (cv_if (cv_ispair cv_v)
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))
              (cv.Num 0)))
          (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_word_cse_arithWrites cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
         (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))
            (cv_if (cv_ispair cv_v) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 0)))) -/
def cv_word_cse_arithWrites (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))
        (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_word_cse_can_mem_arith cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_mod (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))
               (cv_mod (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 2)) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
               (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2)) (cv$Num 0))
            (cv_if (cv_ispair cv_v)
               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     (cv_if (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))
                        (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 2)) (cv$Num 0)) (cv$Num 0)))
               (cv$Num 0)))) -/
def cv_word_cse_can_mem_arith (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_mod (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2)) (cv_mod (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 2))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
          (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2)) (cv.Num 0))
        (cv_if (cv_ispair cv_v)
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_if (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))
                (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 2)) (cv.Num 0))
              (cv.Num 0)))
          (cv.Num 0))))

/- HOL4: ∀cv_avoid cv_data cv_r.
    cv_word_cse_canonicalRegs' cv_avoid cv_data cv_r =
    (let cv0 = cv_word_cse_canonicalRegs cv_data cv_r in cv_if (cv_eq cv0 cv_avoid) cv_r cv0) -/
def cv_word_cse_canonicalRegs' (cv_avoid : cv) (cv_data : cv) (cv_r : cv) : cv :=
  let cv0 := cv_word_cse_canonicalRegs cv_data cv_r;
  cv_if (cv_eq cv0 cv_avoid) cv_r cv0

/- HOL4: ∀cv_avoid cv_data cv_v.
    cv_word_cse_canonicalImmReg' cv_avoid cv_data cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_word_cse_canonicalRegs' cv_avoid cv_data (cv_snd cv_v)))
         (cv$Num 0)) -/
def cv_word_cse_canonicalImmReg' (cv_avoid : cv) (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_word_cse_canonicalRegs' cv_avoid cv_data (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_canonicalArith cv_data cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair
                        (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv$Pair
                           (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data
                              (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv$Pair
                        (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data
                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv$Pair (cv$Num 6)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv$Pair
                        (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data
                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv$Pair (cv$Num 5)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv$Pair
                        (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data
                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv$Pair
                              (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv$Pair (cv$Num 1)
               (cv$Pair (cv_fst (cv_snd cv_v))
                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                     (cv$Pair
                        (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                           (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_word_cse_canonicalImmReg' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                           (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
            (cv_if (cv_ispair cv_v)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv$Pair
                           (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                              (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                           (cv_word_cse_canonicalImmReg' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0)))) -/
def cv_word_cse_canonicalArith (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv.Pair
                  (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
        (cv.Pair (cv.Num 7)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair
                (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv.Pair (cv.Num 6)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair
                (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv.Pair (cv.Num 5)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair
                (cv_word_cse_canonicalRegs' (cv_fst (cv_snd cv_v)) cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv.Pair (cv.Num 1)
          (cv.Pair (cv_fst (cv_snd cv_v))
            (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
              (cv.Pair
                (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                  (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_word_cse_canonicalImmReg' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
        (cv_if (cv_ispair cv_v)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair
                  (cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_word_cse_canonicalImmReg' (cv_fst (cv_snd (cv_snd cv_v))) cv_data
                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
          (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_word_cse_firstRegOfArith cv_v =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_fst (cv_snd cv_v))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_fst (cv_snd cv_v))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))) -/
def cv_word_cse_firstRegOfArith (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_v)) (cv_fst (cv_snd cv_v))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_fst (cv_snd cv_v))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair cv_v) (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))))

/- HOL4: ∀cv_v.
    cv_word_cse_fpWrites cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v)) (cv$Num 0)
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v)) (cv$Num 0)
               (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0))))) (cv$Num 0))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Num 0)
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0))
               (cv_if (cv_ispair cv_v) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0))))) -/
def cv_word_cse_fpWrites (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v)) (cv.Num 0)
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v)) (cv.Num 0)
          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
      (cv.Num 0))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Num 0)
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0))
          (cv_if (cv_ispair cv_v) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 0)) (cv.Num 0)))))

/- HOL4: ∀cv.
    cv_word_cse_empty_data cv =
    cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))) -/
def cv_word_cse_empty_data (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0)
    (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0))))

/- HOL4: ∀cv_data cv_write_to_reg.
    cv_word_cse_invalidate_data cv_data cv_write_to_reg =
    cv_if (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_write_to_reg) cv_data
      (cv_word_cse_empty_data (cv$Num 0)) -/
def cv_word_cse_invalidate_data (cv_data : cv) (cv_write_to_reg : cv) : cv :=
  cv_if (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_write_to_reg) cv_data
    (cv_word_cse_empty_data (cv.Num 0))

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_invalidate_regs cv_data cv_v =
    cv_if (cv_ispair cv_v)
      (cv_word_cse_invalidate_regs (cv_word_cse_invalidate_data cv_data (cv_fst cv_v)) (cv_snd cv_v)) cv_data -/
def cv_word_cse_invalidate_regs (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_word_cse_invalidate_regs (cv_word_cse_invalidate_data cv_data (cv_fst cv_v)) (cv_snd cv_v))
    cv_data

/- HOL4: ∀cv_v. cv_word_cse_is_store cv_v = cv_if (cv_lt (cv$Num 3) cv_v) (cv$Num 1) (cv$Num 0) -/
def cv_word_cse_is_store (cv_v : cv) : cv := cv_if (cv_lt (cv.Num 3) cv_v) (cv.Num 1) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_word_cse_memOpToNum cv_v =
    cv_if (cv_lt (cv$Num 3) cv_v)
      (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 45) (cv$Num 24))
         (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 47) (cv$Num 23)))
      (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 44) (cv$Num 46))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 22) (cv$Num 21))) -/
def cv_word_cse_memOpToNum (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_v)
    (cv_if (cv_lt (cv.Num 5) cv_v) (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 45) (cv.Num 24))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 47) (cv.Num 23)))
    (cv_if (cv_lt (cv.Num 1) cv_v) (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 44) (cv.Num 46))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 22) (cv.Num 21)))

/- HOL4: ∀cv_op cv_a cv_ofs.
    cv_word_cse_loadToNumList cv_op cv_a cv_ofs =
    cv$Pair (cv_word_cse_memOpToNum cv_op)
      (cv$Pair (cv_add cv_a (cv$Num 100)) (cv$Pair (cv_word_cse_intToNum cv_ofs) (cv$Num 0))) -/
def cv_word_cse_loadToNumList (cv_op : cv) (cv_a : cv) (cv_ofs : cv) : cv :=
  cv.Pair (cv_word_cse_memOpToNum cv_op)
    (cv.Pair (cv_add cv_a (cv.Num 100)) (cv.Pair (cv_word_cse_intToNum cv_ofs) (cv.Num 0)))

/- HOL4: ∀cv_data cv_r.
    cv_word_cse_register_read cv_data cv_r =
    cv_if
      (cv_if (cv_sub (cv$Num 1) (cv_sub (cv$Num 1) (cv_mod cv_r (cv$Num 2))))
         (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_r) (cv$Num 0))
      (cv_if (cv_ispair cv_data)
         (cv$Pair
            (cv_insert cv_r cv_r
               (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                  (cv$Pair (cv_fst cv_data)
                     (cv$Pair (cv_fst (cv_snd cv_data))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
            (cv$Pair (cv_fst (cv_snd cv_data))
               (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
         (cv$Num 0)) cv_data -/
def cv_word_cse_register_read (cv_data : cv) (cv_r : cv) : cv :=
  cv_if
    (cv_if (cv_sub (cv.Num 1) (cv_sub (cv.Num 1) (cv_mod cv_r (cv.Num 2))))
      (cv_word_cse_keep_data (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_data) cv_r) (cv.Num 0))
    (cv_if (cv_ispair cv_data)
      (cv.Pair
        (cv_insert cv_r cv_r
          (cv_word_cse_recordtype.knowledge.seldef.to_canonical
            (cv.Pair (cv_fst cv_data)
              (cv.Pair (cv_fst (cv_snd cv_data))
                (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
        (cv.Pair (cv_fst (cv_snd cv_data))
          (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
      (cv.Num 0))
    cv_data

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_register_reads cv_data cv_v =
    cv_if (cv_ispair cv_v) (cv_word_cse_register_reads (cv_word_cse_register_read cv_data (cv_fst cv_v)) (cv_snd cv_v))
      cv_data -/
def cv_word_cse_register_reads (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_word_cse_register_reads (cv_word_cse_register_read cv_data (cv_fst cv_v)) (cv_snd cv_v))
    cv_data

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_word_cseInst cv_data cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
            (cv$Pair (cv_word_cse_invalidate_regs cv_data (cv_word_cse_fpWrites (cv_snd cv_v)))
               (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 4) (cv_snd cv_v))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv_if (cv_word_cse_is_store (cv_fst (cv_snd cv_v)))
                  (cv$Pair
                     (cv_if (cv_ispair cv_data)
                        (cv$Pair (cv_fst cv_data)
                           (cv$Pair (cv_fst (cv_snd cv_data))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv$Num 0))))) (cv$Num 0))
                     (cv$Pair (cv$Num 2)
                        (cv$Pair (cv$Num 3)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (let
                     cv0 = cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v)))
                   in
                     cv_if
                       (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))) (cv$Num 1)
                          (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2)))
                             (cv$Num 1) (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v))))))
                       (cv$Pair cv0
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                         (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                       (let
                          cv1 =
                            cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv0
                              (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv_word_cse_add_to_load_aux (cv_word_cse_register_read cv0 cv1)
                            (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv_word_cse_loadToNumList (cv_fst (cv_snd cv_v)) cv1
                               (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv$Pair (cv$Num 2)
                               (cv$Pair (cv$Num 3)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                           (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (let
               cv0 = cv_word_cse_firstRegOfArith (cv_snd cv_v);
               cv1 = cv_word_cse_invalidate_regs cv_data (cv_word_cse_arithWrites (cv_snd cv_v));
               cv2 = cv_word_cse_canonicalArith cv1 (cv_snd cv_v);
               cv3 = cv_word_cse_arithReads cv2
             in
               cv_if (cv_if (cv_word_cse_can_mem_arith cv2) (cv_sub (cv$Num 1) (cv_list_mem cv0 cv3)) (cv$Num 0))
                 (cv_word_cse_add_to_data (cv_word_cse_register_reads cv1 cv3) cv0 (cv$Pair (cv$Num 2) cv2)
                    (cv$Pair (cv$Num 2) (cv_snd cv_v)))
                 (cv$Pair cv1 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 2) (cv_snd cv_v)))))
            (let
               cv0 = cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v))
             in
               cv_if (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv$Num 2)))
                 (cv$Pair cv0
                    (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                 (cv_word_cse_add_to_data_const cv0 (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
      (cv$Pair cv_data (cv$Pair (cv$Num 2) (cv$Num 0))) -/
def cv_word_cse_word_cseInst (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv.Pair (cv_word_cse_invalidate_regs cv_data (cv_word_cse_fpWrites (cv_snd cv_v)))
          (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 4) (cv_snd cv_v))))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if (cv_word_cse_is_store (cv_fst (cv_snd cv_v)))
            (cv.Pair
              (cv_if (cv_ispair cv_data)
                (cv.Pair (cv_fst cv_data)
                  (cv.Pair (cv_fst (cv_snd cv_data))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv.Num 0)))))
                (cv.Num 0))
              (cv.Pair (cv.Num 2)
                (cv.Pair (cv.Num 3)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
            (let cv0 := cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v)));
            cv_if
              (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2))) (cv.Num 1)
                (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))) (cv.Num 1)
                  (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v))))))
              (cv.Pair cv0
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
              (let cv1 :=
                cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv0 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              cv_word_cse_add_to_load_aux (cv_word_cse_register_read cv0 cv1) (cv_fst (cv_snd (cv_snd cv_v)))
                (cv_word_cse_loadToNumList (cv_fst (cv_snd cv_v)) cv1 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 3)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (let cv0 := cv_word_cse_firstRegOfArith (cv_snd cv_v);
        let cv1 := cv_word_cse_invalidate_regs cv_data (cv_word_cse_arithWrites (cv_snd cv_v));
        let cv2 := cv_word_cse_canonicalArith cv1 (cv_snd cv_v);
        let cv3 := cv_word_cse_arithReads cv2;
        cv_if (cv_if (cv_word_cse_can_mem_arith cv2) (cv_sub (cv.Num 1) (cv_list_mem cv0 cv3)) (cv.Num 0))
          (cv_word_cse_add_to_data (cv_word_cse_register_reads cv1 cv3) cv0 (cv.Pair (cv.Num 2) cv2)
            (cv.Pair (cv.Num 2) (cv_snd cv_v)))
          (cv.Pair cv1 (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv_snd cv_v)))))
        (let cv0 := cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v));
        cv_if (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv.Num 2)))
          (cv.Pair cv0
            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
          (cv_word_cse_add_to_data_const cv0 (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
    (cv.Pair cv_data (cv.Pair (cv.Num 2) (cv.Num 0)))

/- HOL4: ∀cv_op cv_r2.
    cv_word_cse_OpCurrHeapToNumList cv_op cv_r2 =
    cv$Pair (cv$Num 0) (cv$Pair (cv_word_cse_arithOpToNum cv_op) (cv$Pair (cv_add cv_r2 (cv$Num 100)) (cv$Num 0))) -/
def cv_word_cse_OpCurrHeapToNumList (cv_op : cv) (cv_r2 : cv) : cv :=
  cv.Pair (cv.Num 0) (cv.Pair (cv_word_cse_arithOpToNum cv_op) (cv.Pair (cv_add cv_r2 (cv.Num 100)) (cv.Num 0)))

/- HOL4: ∀cv_v cv_m.
    cv_word_cse_map_insert cv_v cv_m =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv_word_cse_map_insert (cv_snd cv_v) cv_m))
         (cv$Num 0)) cv_m -/
def cv_word_cse_map_insert (cv_v : cv) (cv_m : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_insert (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv_word_cse_map_insert (cv_snd cv_v) cv_m)) (cv.Num 0))
    cv_m

/- HOL4: ∀cv_data cv_moves.
    cv_word_cse_canonicalMoveRegs cv_data cv_moves =
    (let
       cv0 = cv_word_cse_register_reads cv_data (cv_map_snd cv_moves)
     in
       cv_if (cv_EVERY_keep_data_recordtype_kno (cv_map_fst cv_moves) cv0)
         (let
            cv1 = cv_FILTER_lam_pair_CASE_lam_lam__ cv_moves;
            cv2 = cv_MAP_lam_pair_CASE_lam_lam___ca cv1 cv0;
            cv3 = cv_word_cse_map_insert cv2 (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv0);
            cv4 = cv_MAP_lam_pair_CASE_lam_lam__ cv2;
            cv5 = cv_word_cse_map_insert cv4 (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0)
          in
            cv_if (cv_ispair cv0)
              (cv$Pair cv3
                 (cv$Pair cv5
                    (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
              (cv$Num 0)) (cv_word_cse_empty_data (cv$Num 0))) -/
def cv_word_cse_canonicalMoveRegs (cv_data : cv) (cv_moves : cv) : cv :=
  let cv0 := cv_word_cse_register_reads cv_data (cv_map_snd cv_moves);
  cv_if (cv_EVERY_keep_data_recordtype_kno (cv_map_fst cv_moves) cv0)
    (let cv1 := cv_FILTER_lam_pair_CASE_lam_lam__ cv_moves;
    let cv2 := cv_MAP_lam_pair_CASE_lam_lam___ca cv1 cv0;
    let cv3 := cv_word_cse_map_insert cv2 (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv0);
    let cv4 := cv_MAP_lam_pair_CASE_lam_lam__ cv2;
    let cv5 := cv_word_cse_map_insert cv4 (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0);
    cv_if (cv_ispair cv0)
      (cv.Pair cv3
        (cv.Pair cv5
          (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
      (cv.Num 0))
    (cv_word_cse_empty_data (cv.Num 0))

/- HOL4: ∀cv_v.
    cv_word_cse_dest_Var cv_v =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Num 0)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv_v))) (cv$Num 0)) -/
def cv_word_cse_dest_Var (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Num 0)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv_v cv_t.
    cv_sptree_inter_eq cv_v cv_t =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_t))) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_mk_BS (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv_fst (cv_snd (cv_snd cv_v)))
                           (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
                        (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                           (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t))))))
                     (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
                  (cv_if (cv_eq (cv_snd cv_t) (cv_fst (cv_snd (cv_snd cv_v))))
                     (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))
            (cv_if (cv_ispair cv_t)
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                     (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_sptree_inter_eq (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
                     (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                        (cv_sptree_inter_eq (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t))))) (cv$Num 0)) (cv$Num 0)))
         (cv_if (cv_ispair cv_t)
            (cv_if (cv_lt (cv$Num 1) (cv_fst cv_t))
               (cv_if (cv_lt (cv$Num 2) (cv_fst cv_t))
                  (cv_if (cv_eq (cv_snd cv_v) (cv_fst (cv_snd (cv_snd cv_t)))) (cv$Pair (cv$Num 1) (cv_snd cv_v))
                     (cv$Num 0)) (cv$Num 0))
               (cv_if (cv_eq (cv_snd cv_v) (cv_snd cv_t)) (cv$Pair (cv$Num 1) (cv_snd cv_v)) (cv$Num 0))) (cv$Num 0)))
      (cv$Num 0) -/
def cv_sptree_inter_eq (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_t))) (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_mk_BS (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t)))))
                (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                  (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_t))))))
              (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_sptree_inter_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd cv_t)))))
            (cv_if (cv_eq (cv_snd cv_t) (cv_fst (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv.Num 0)))
          (cv.Num 0))
        (cv_if (cv_ispair cv_t)
          (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
            (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
              (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_sptree_inter_eq (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_t)))))
              (cv_mk_BN (cv_sptree_inter_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_t)))
                (cv_sptree_inter_eq (cv_snd (cv_snd cv_v)) (cv_snd (cv_snd cv_t)))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_ispair cv_t)
        (cv_if (cv_lt (cv.Num 1) (cv_fst cv_t))
          (cv_if (cv_lt (cv.Num 2) (cv_fst cv_t))
            (cv_if (cv_eq (cv_snd cv_v) (cv_fst (cv_snd (cv_snd cv_t)))) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0))
            (cv.Num 0))
          (cv_if (cv_eq (cv_snd cv_v) (cv_snd cv_t)) (cv.Pair (cv.Num 1) (cv_snd cv_v)) (cv.Num 0)))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: ∀cv_v cv_m2 cv_acc.
    cv_word_cse_bm_inter_eq_acc cv_m2 cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_word_cse_bm_inter_eq_acc cv_m2 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
         (cv_word_cse_bm_inter_eq_acc cv_m2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_if
               (cv_eq (cv_lookup_listCmp (cv_fst (cv_snd cv_v)) cv_m2)
                  (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
               (cv_insert_listCmp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) cv_acc) cv_acc))) cv_acc -/
def cv_word_cse_bm_inter_eq_acc (cv_m2 : cv) (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_word_cse_bm_inter_eq_acc cv_m2 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
      (cv_word_cse_bm_inter_eq_acc cv_m2 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
        (cv_if
          (cv_eq (cv_lookup_listCmp (cv_fst (cv_snd cv_v)) cv_m2) (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
          (cv_insert_listCmp (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) cv_acc) cv_acc)))
    cv_acc

/- HOL4: ∀cv_m1 cv_m2. cv_word_cse_bm_inter_eq cv_m1 cv_m2 = cv_word_cse_bm_inter_eq_acc cv_m2 cv_m1 (cv$Num 0) -/
def cv_word_cse_bm_inter_eq (cv_m1 : cv) (cv_m2 : cv) : cv :=
  cv_word_cse_bm_inter_eq_acc cv_m2 cv_m1 (cv.Num 0)

/- HOL4: ∀cv_d1 cv_d2.
    cv_word_cse_merge_data cv_d1 cv_d2 =
    cv$Pair
      (cv_sptree_inter_eq (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_d1)
         (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_d2))
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_d1) cv_d2)
            (cv$Pair
               (cv_word_cse_bm_inter_eq (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_d1)
                  (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_d2))
               (cv_word_cse_bm_inter_eq (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_d1)
                  (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_d2))))) -/
def cv_word_cse_merge_data (cv_d1 : cv) (cv_d2 : cv) : cv :=
  cv.Pair
    (cv_sptree_inter_eq (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_d1)
      (cv_word_cse_recordtype.knowledge.seldef.to_canonical cv_d2))
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv_FILTER_lam_pair_CASE_lam_lam___1 (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_d1) cv_d2)
        (cv.Pair
          (cv_word_cse_bm_inter_eq (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_d1)
            (cv_word_cse_recordtype.knowledge.seldef.instrs_mem cv_d2))
          (cv_word_cse_bm_inter_eq (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_d1)
            (cv_word_cse_recordtype.knowledge.seldef.loads_mem cv_d2)))))

/- HOL4: ∀cv_v cv_data.
    cv_word_cse_word_cse cv_data cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                     (cv$Pair (cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v)))
                        (cv$Pair (cv$Num 25)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                     (let
                        cv0 =
                          cv_if (cv_word_cse_is_store (cv_fst (cv_snd cv_v))) cv_data
                            (cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                      in
                        cv$Pair cv0
                          (cv$Pair (cv$Num 24)
                             (cv$Pair (cv_fst (cv_snd cv_v))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (cv$Pair cv_data (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                  (let
                     cv0 = cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v))
                   in
                     cv_word_cse_add_to_data_aux cv0 (cv_fst (cv_snd cv_v))
                       (cv$Pair (cv$Num 48) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Num 0)))
                       (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if
                          (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 2))) (cv$Num 1)
                             (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v)))))
                          (cv$Pair cv0
                             (cv$Pair (cv$Num 19)
                                (cv$Pair (cv_fst (cv_snd cv_v))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (let
                             cv1 =
                               cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv0
                                 (cv_snd (cv_snd (cv_snd cv_v)));
                             cv2 = cv_word_cse_OpCurrHeapToNumList (cv_fst (cv_snd cv_v)) cv1
                           in
                             cv_word_cse_add_to_data_aux (cv_word_cse_register_read cv0 cv1)
                               (cv_fst (cv_snd (cv_snd cv_v))) cv2
                               (cv$Pair (cv$Num 19)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                     (cv$Pair cv_data (cv$Pair (cv$Num 17) (cv_snd cv_v))))
                  (cv$Pair cv_data (cv$Pair (cv$Num 16) (cv_snd cv_v))))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (cv$Pair cv_data (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv$Pair cv_data (cv$Pair (cv$Num 14) (cv_snd cv_v))))
                  (let
                     cv0 =
                       cv_word_cse_invalidate_regs cv_data
                         (cv$Pair (cv_fst (cv_snd cv_v))
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)))))
                   in
                     cv$Pair
                       (cv_if (cv_ispair cv0)
                          (cv$Pair (cv_fst cv0)
                             (cv$Pair (cv_fst (cv_snd cv0))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv$Num 0))))) (cv$Num 0))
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
                     (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                        (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (let
                        cv0 = cv_word_cse_word_cse (cv_word_cse_empty_data (cv$Num 0)) (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv0)
                          (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                             (cv$Pair (cv$Num 11)
                                (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (cv$Num 0)))
                  (let
                     cv0 = cv_word_cse_word_cse cv_data (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                   in
                     cv_if (cv_ispair cv0)
                       (let
                          cv1 = cv_word_cse_word_cse cv_data (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        in
                          cv_if (cv_ispair cv1)
                            (cv$Pair (cv_word_cse_merge_data (cv_fst cv0) (cv_fst cv1))
                               (cv$Pair (cv$Num 10)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                           (cv$Pair (cv_snd cv0) (cv_snd cv1))))))) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_cse_word_cse cv_data (cv_fst (cv_snd cv_v))
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_cse_word_cse (cv_fst cv0) (cv_snd (cv_snd cv_v))
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv_fst cv1) (cv$Pair (cv$Num 9) (cv$Pair (cv_snd cv0) (cv_snd cv1))))
                               (cv$Num 0)) (cv$Num 0))
                     (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                  (let
                     cv0 = cv_word_cse_word_cse cv_data (cv_snd cv_v)
                   in
                     cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 7) (cv_snd cv0))) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair
                        (cv_if (cv_ispair cv_data)
                           (cv$Pair (cv_fst cv_data)
                              (cv$Pair (cv_fst (cv_snd cv_data))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv$Num 0))))) (cv$Num 0))
                        (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 6))
                        (cv$Pair (cv_word_cse_empty_data (cv$Num 0))
                           (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                        (let
                           cv0 =
                             cv_FILTER_lam_pair_CASE_lam_lam___2
                               (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_data) (cv_fst (cv_snd cv_v));
                           cv1 = cv_word_cse_dest_Var (cv_snd (cv_snd cv_v))
                         in
                           cv_if (cv_ispair cv1)
                             (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_snd cv1) (cv$Num 2)))
                                (cv$Pair
                                   (cv_if (cv_ispair cv_data)
                                      (cv$Pair (cv_fst cv_data)
                                         (cv$Pair (cv_fst (cv_snd cv_data))
                                            (cv$Pair cv0
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
                                   (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                                (cv$Pair
                                   (cv_if (cv_ispair cv_data)
                                      (cv$Pair
                                         (cv_insert (cv_snd cv1)
                                            (cv_misc_lookup_any (cv_snd cv1)
                                               (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                                  (cv$Pair (cv_fst cv_data)
                                                     (cv$Pair (cv_fst (cv_snd cv_data))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))))
                                               (cv_snd cv1))
                                            (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                               (cv$Pair (cv_fst cv_data)
                                                  (cv$Pair (cv_fst (cv_snd cv_data))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                           (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                                         (cv$Pair (cv_fst (cv_snd cv_data))
                                            (cv$Pair
                                               (cv$Pair
                                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                                     (cv_word_cse_canonicalRegs
                                                        (cv$Pair (cv_fst cv_data)
                                                           (cv$Pair (cv_fst (cv_snd cv_data))
                                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
                                                        (cv_snd cv1))) cv0)
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
                                   (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                             (cv$Pair
                                (cv_if (cv_ispair cv_data)
                                   (cv$Pair (cv_fst cv_data)
                                      (cv$Pair (cv_fst (cv_snd cv_data))
                                         (cv$Pair cv0
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                               (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))) (cv$Num 0))
                                (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
                  (let
                     cv0 = cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v));
                     cv1 = cv_ALOOKUP (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv0) (cv_snd (cv_snd cv_v))
                   in
                     cv_if (cv_ispair cv1)
                       (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv$Num 2)))
                          (cv$Pair cv0
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv_misc_lookup_any (cv_snd cv1)
                                            (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0) (cv_snd cv1)))
                                      (cv$Num 0)))))
                          (cv$Pair
                             (cv_if (cv_ispair cv0)
                                (cv$Pair
                                   (cv_insert (cv_fst (cv_snd cv_v)) (cv_snd cv1)
                                      (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                         (cv$Pair (cv_fst cv0)
                                            (cv$Pair (cv_fst (cv_snd cv0))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                     (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                   (cv$Pair
                                      (cv_insert (cv_snd cv1) (cv_fst (cv_snd cv_v))
                                         (cv_word_cse_recordtype.knowledge.seldef.to_latest
                                            (cv$Pair (cv_fst cv0)
                                               (cv$Pair (cv_fst (cv_snd cv0))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                        (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))) (cv$Num 0))
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair
                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                         (cv_misc_lookup_any (cv_snd cv1)
                                            (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0) (cv_snd cv1)))
                                      (cv$Num 0))))))
                       (cv_if (cv_sub (cv$Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv$Num 2)))
                          (cv$Pair cv0 (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                          (cv$Pair
                             (cv_if (cv_ispair cv0)
                                (cv$Pair
                                   (cv_insert (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_v))
                                      (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                         (cv$Pair (cv_fst cv0)
                                            (cv$Pair (cv_fst (cv_snd cv0))
                                               (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                     (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                   (cv$Pair
                                      (cv_insert (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_v))
                                         (cv_word_cse_recordtype.knowledge.seldef.to_latest
                                            (cv$Pair (cv_fst cv0)
                                               (cv$Pair (cv_fst (cv_snd cv0))
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                        (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                      (cv$Pair
                                         (cv$Pair (cv$Pair (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv_v)))
                                            (cv_word_cse_recordtype.knowledge.seldef.gets_mem
                                               (cv$Pair (cv_fst cv0)
                                                  (cv$Pair (cv_fst (cv_snd cv0))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv0)))
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                                           (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                            (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))))) (cv$Num 0))
                             (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair cv_data (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                     (let
                        cv0 = cv_word_cse_word_cseInst cv_data (cv_snd cv_v)
                      in
                        cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_snd cv0)) (cv$Num 0)))
                  (let
                     cv0 = cv_word_cse_canonicalMoveRegs cv_data (cv_snd (cv_snd cv_v))
                   in
                     cv$Pair cv0 (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair cv_data (cv$Num 18)) (cv$Pair cv_data (cv$Num 0))) -/
def cv_word_cse_word_cse : cv → cv → cv
  | cv_data, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
        cv_if (cv_lt (cv.Num 19) (cv_fst cv_v))
          (cv_if (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 24) (cv_fst cv_v))
                (cv.Pair (cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v)))
                  (cv.Pair (cv.Num 25)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                (let cv0 :=
                  cv_if (cv_word_cse_is_store (cv_fst (cv_snd cv_v))) cv_data
                    (cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v))));
                cv.Pair cv0
                  (cv.Pair (cv.Num 24)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
              (cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (cv.Pair cv_data (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                  (cv.Pair (cv.Num 21)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
              (let cv0 := cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v));
              cv_word_cse_add_to_data_aux cv0 (cv_fst (cv_snd cv_v))
                (cv.Pair (cv.Num 48) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Num 0)))
                (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (let cv0 := cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd (cv_snd cv_v)));
                cv_if
                  (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 2))) (cv.Num 1)
                    (cv_eq (cv_snd (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv.Pair cv0
                    (cv.Pair (cv.Num 19)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (let cv1 :=
                    cv_word_cse_canonicalRegs' (cv_fst (cv_snd (cv_snd cv_v))) cv0 (cv_snd (cv_snd (cv_snd cv_v)));
                  let cv2 := cv_word_cse_OpCurrHeapToNumList (cv_fst (cv_snd cv_v)) cv1;
                  cv_word_cse_add_to_data_aux (cv_word_cse_register_read cv0 cv1) (cv_fst (cv_snd (cv_snd cv_v))) cv2
                    (cv.Pair (cv.Num 19)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))))
                (cv.Pair cv_data (cv.Pair (cv.Num 17) (cv_snd cv_v))))
              (cv.Pair cv_data (cv.Pair (cv.Num 16) (cv_snd cv_v))))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (cv.Pair cv_data (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv.Pair cv_data (cv.Pair (cv.Num 14) (cv_snd cv_v))))
              (let cv0 :=
                cv_word_cse_invalidate_regs cv_data
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))));
              cv.Pair
                (cv_if (cv_ispair cv0)
                  (cv.Pair (cv_fst cv0)
                    (cv.Pair (cv_fst (cv_snd cv0))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv.Num 0)))))
                  (cv.Num 0))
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
                cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                  (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              else
                let cv0 := cv_word_cse_word_cse (cv_word_cse_empty_data (cv.Num 0)) (cv_fst (cv_snd (cv_snd cv_v)));
                cv_if (cv_ispair cv0)
                  (cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                    (cv.Pair (cv.Num 11)
                      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_snd cv0) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  (cv.Num 0)
            else
              let cv0 := cv_word_cse_word_cse cv_data (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              if h : c2b (cv_ispair cv0) then
                let cv1 := cv_word_cse_word_cse cv_data (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                cv_if (cv_ispair cv1)
                  (cv.Pair (cv_word_cse_merge_data (cv_fst cv0) (cv_fst cv1))
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv_fst (cv_snd cv_v))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv_snd cv0) (cv_snd cv1)))))))
                  (cv.Num 0)
              else cv.Num 0
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                let cv0 := cv_word_cse_word_cse cv_data (cv_fst (cv_snd cv_v));
                if h : c2b (cv_ispair cv0) then
                  let cv1 := cv_word_cse_word_cse (cv_fst cv0) (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv1) (cv.Pair (cv_fst cv1) (cv.Pair (cv.Num 9) (cv.Pair (cv_snd cv0) (cv_snd cv1))))
                    (cv.Num 0)
                else cv.Num 0
              else
                cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
            else
              let cv0 := cv_word_cse_word_cse cv_data (cv_snd cv_v);
              cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv.Pair (cv.Num 7) (cv_snd cv0))) (cv.Num 0)
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair
                  (cv_if (cv_ispair cv_data)
                    (cv.Pair (cv_fst cv_data)
                      (cv.Pair (cv_fst (cv_snd cv_data))
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data)))) (cv.Num 0)))))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 6))
                  (cv.Pair (cv_word_cse_empty_data (cv.Num 0))
                    (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (let cv0 :=
                    cv_FILTER_lam_pair_CASE_lam_lam___2 (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv_data)
                      (cv_fst (cv_snd cv_v));
                  let cv1 := cv_word_cse_dest_Var (cv_snd (cv_snd cv_v));
                  cv_if (cv_ispair cv1)
                    (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_snd cv1) (cv.Num 2)))
                      (cv.Pair
                        (cv_if (cv_ispair cv_data)
                          (cv.Pair (cv_fst cv_data)
                            (cv.Pair (cv_fst (cv_snd cv_data))
                              (cv.Pair cv0
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
                          (cv.Num 0))
                        (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv_if (cv_ispair cv_data)
                          (cv.Pair
                            (cv_insert (cv_snd cv1)
                              (cv_misc_lookup_any (cv_snd cv1)
                                (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                  (cv.Pair (cv_fst cv_data)
                                    (cv.Pair (cv_fst (cv_snd cv_data))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_data)))))))))
                                (cv_snd cv1))
                              (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                                (cv.Pair (cv_fst cv_data)
                                  (cv.Pair (cv_fst (cv_snd cv_data))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))))
                            (cv.Pair (cv_fst (cv_snd cv_data))
                              (cv.Pair
                                (cv.Pair
                                  (cv.Pair (cv_fst (cv_snd cv_v))
                                    (cv_word_cse_canonicalRegs
                                      (cv.Pair (cv_fst cv_data)
                                        (cv.Pair (cv_fst (cv_snd cv_data))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_data)))
                                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                              (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
                                      (cv_snd cv1)))
                                  cv0)
                                (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
                          (cv.Num 0))
                        (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
                    (cv.Pair
                      (cv_if (cv_ispair cv_data)
                        (cv.Pair (cv_fst cv_data)
                          (cv.Pair (cv_fst (cv_snd cv_data))
                            (cv.Pair cv0
                              (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data))))
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_data))))))))
                        (cv.Num 0))
                      (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
              (let cv0 := cv_word_cse_invalidate_data cv_data (cv_fst (cv_snd cv_v));
              let cv1 := cv_ALOOKUP (cv_word_cse_recordtype.knowledge.seldef.gets_mem cv0) (cv_snd (cv_snd cv_v));
              cv_if (cv_ispair cv1)
                (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv.Num 2)))
                  (cv.Pair cv0
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv_misc_lookup_any (cv_snd cv1) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0)
                              (cv_snd cv1)))
                          (cv.Num 0)))))
                  (cv.Pair
                    (cv_if (cv_ispair cv0)
                      (cv.Pair
                        (cv_insert (cv_fst (cv_snd cv_v)) (cv_snd cv1)
                          (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv_fst (cv_snd cv0))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                        (cv.Pair
                          (cv_insert (cv_snd cv1) (cv_fst (cv_snd cv_v))
                            (cv_word_cse_recordtype.knowledge.seldef.to_latest
                              (cv.Pair (cv_fst cv0)
                                (cv.Pair (cv_fst (cv_snd cv0))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                      (cv.Num 0))
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv_fst (cv_snd cv_v))
                            (cv_misc_lookup_any (cv_snd cv1) (cv_word_cse_recordtype.knowledge.seldef.to_latest cv0)
                              (cv_snd cv1)))
                          (cv.Num 0))))))
                (cv_if (cv_sub (cv.Num 1) (cv_mod (cv_fst (cv_snd cv_v)) (cv.Num 2)))
                  (cv.Pair cv0 (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                  (cv.Pair
                    (cv_if (cv_ispair cv0)
                      (cv.Pair
                        (cv_insert (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_v))
                          (cv_word_cse_recordtype.knowledge.seldef.to_canonical
                            (cv.Pair (cv_fst cv0)
                              (cv.Pair (cv_fst (cv_snd cv0))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                        (cv.Pair
                          (cv_insert (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd cv_v))
                            (cv_word_cse_recordtype.knowledge.seldef.to_latest
                              (cv.Pair (cv_fst cv0)
                                (cv.Pair (cv_fst (cv_snd cv0))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                          (cv.Pair
                            (cv.Pair (cv.Pair (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv_v)))
                              (cv_word_cse_recordtype.knowledge.seldef.gets_mem
                                (cv.Pair (cv_fst cv0)
                                  (cv.Pair (cv_fst (cv_snd cv0))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv0)))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))) (cv_snd (cv_snd (cv_snd (cv_snd cv0))))))))
                      (cv.Num 0))
                    (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair cv_data (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                (let cv0 := cv_word_cse_word_cseInst cv_data (cv_snd cv_v);
                cv_if (cv_ispair cv0) (cv.Pair (cv_fst cv0) (cv_snd cv0)) (cv.Num 0)))
              (let cv0 := cv_word_cse_canonicalMoveRegs cv_data (cv_snd (cv_snd cv_v));
              cv.Pair cv0 (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair cv_data (cv.Num 18)) (cv.Pair cv_data (cv.Num 0))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_prog.
    cv_word_cse_word_common_subexp_elim cv_prog =
    (let
       cv0 = cv_word_cse_word_cse (cv_word_cse_empty_data (cv$Num 0)) cv_prog
     in
       cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Num 0)) -/
def cv_word_cse_word_common_subexp_elim (cv_prog : cv) : cv :=
  let cv0 := cv_word_cse_word_cse (cv_word_cse_empty_data (cv.Num 0)) cv_prog;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Num 0)

/- HOL4: from_ternaryComparisons_ternaryComparisons_ordering Less = cv$Num 0 ∧
  from_ternaryComparisons_ternaryComparisons_ordering Equal = cv$Num 1 ∧
  from_ternaryComparisons_ternaryComparisons_ordering Greater = cv$Num 2 -/
def from_ternaryComparisons_ternaryComparisons_ordering : ordering → cv
  | LESS => cv.Num 0
  | EQUAL => cv.Num 1
  | GREATER => cv.Num 2

/- HOL4: ∀cv_data cv_regs. cv_word_cse_canonicalMultRegs cv_data cv_regs = cv_MAP_canonicalRegs cv_regs cv_data -/
def cv_word_cse_canonicalMultRegs (cv_data : cv) (cv_regs : cv) : cv := cv_MAP_canonicalRegs cv_regs cv_data

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_canonicalImmReg cv_data cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_snd cv_v))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_word_cse_canonicalRegs cv_data (cv_snd cv_v))) (cv$Num 0)) -/
def cv_word_cse_canonicalImmReg (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_snd cv_v))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_word_cse_canonicalRegs cv_data (cv_snd cv_v))) (cv.Num 0))

/- HOL4: ∀cv_data cv_v.
    cv_word_cse_canonicalFp cv_data cv_v =
    cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
               (cv$Pair (cv$Num 15)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 14)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
               (cv$Pair (cv$Num 13)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Num 12)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))))
         (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
               (cv$Pair (cv$Num 11)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 10)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
               (cv$Pair (cv$Num 9)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Num 8)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
               (cv$Pair (cv$Num 7)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv$Pair (cv$Num 6)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
               (cv$Pair (cv$Num 5)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 4)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
               (cv$Pair (cv$Num 3)
                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
            (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
               (cv$Pair (cv$Num 1)
                  (cv$Pair (cv_fst (cv_snd cv_v))
                     (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
               (cv_if (cv_ispair cv_v)
                  (cv$Pair (cv$Num 0)
                     (cv$Pair (cv_fst (cv_snd cv_v))
                        (cv$Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))))) -/
def cv_word_cse_canonicalFp (cv_data : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 11) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
          (cv.Pair (cv.Num 15)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 14)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v))))))
        (cv_if (cv_lt (cv.Num 12) (cv_fst cv_v))
          (cv.Pair (cv.Num 13)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv.Pair (cv.Num 12)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))))
      (cv_if (cv_lt (cv.Num 9) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 10) (cv_fst cv_v))
          (cv.Pair (cv.Num 11)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 10)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv.Pair (cv.Num 9)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv.Pair (cv.Num 8)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 6) (cv_fst cv_v))
          (cv.Pair (cv.Num 7)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv.Pair (cv.Num 6)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv.Pair (cv.Num 5)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 4)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv.Pair (cv.Num 3)
            (cv.Pair (cv_fst (cv_snd cv_v)) (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd cv_v)))))
          (cv.Pair (cv.Num 2)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v))))))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv.Pair (cv.Num 1)
            (cv.Pair (cv_fst (cv_snd cv_v))
              (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
          (cv_if (cv_ispair cv_v)
            (cv.Pair (cv.Num 0)
              (cv.Pair (cv_fst (cv_snd cv_v))
                (cv.Pair (cv_word_cse_canonicalRegs cv_data (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_word_cse_canonicalRegs cv_data (cv_snd (cv_snd (cv_snd cv_v)))))))
            (cv.Num 0)))))

/- HOL4: ∀cv_n. cv_reg_alloc_is_alloc_var cv_n = cv_eq (cv_mod cv_n (cv$Num 4)) (cv$Num 1) -/
def cv_reg_alloc_is_alloc_var (cv_n : cv) : cv := cv_eq (cv_mod cv_n (cv.Num 4)) (cv.Num 1)

/- HOL4: ∀cv. cv_word_copy_empty_eq cv = cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_word_copy_empty_eq (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Pair (HOL.cv.Num 0) (HOL.cv.Num 0)))

/- HOL4: ∀cv_v.
    cv_word_copy_recordtype.copy_state.seldef.next cv_v =
    cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0) -/
def cv_word_copy_recordtype.copy_state.seldef.next (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)

/- HOL4: ∀cv_cs cv_s cv_y.
    cv_word_copy_set_store_eq cv_cs cv_s cv_y =
    cv_if (cv_reg_alloc_is_alloc_var cv_y)
      (let
         cv0 =
           (let
              cv0 = cv_lookup cv_y (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
            in
              cv_if (cv_ispair cv0)
                (cv_if
                   (cv_eq (cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)) (cv$Num 0))
                   (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv0))) (cv$Num 0))
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair cv_cs)
              (cv$Pair (cv_fst cv_cs)
                 (cv$Pair (cv_fst (cv_snd cv_cs))
                    (cv$Pair
                       (cv$Pair (cv$Pair cv_s (cv_snd cv0))
                          (cv_word_copy_recordtype.copy_state.seldef.store_to_eq
                             (cv$Pair (cv_fst cv_cs)
                                (cv$Pair (cv_fst (cv_snd cv_cs))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_cs))) (cv_snd (cv_snd (cv_snd cv_cs))))))))
                       (cv_snd (cv_snd (cv_snd cv_cs)))))) (cv$Num 0))
           (cv$Pair
              (cv_insert cv_y (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
                 (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs))
              (cv$Pair
                 (cv_insert (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) cv_y
                    (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
                 (cv$Pair
                    (cv$Pair (cv$Pair cv_s (cv_word_copy_recordtype.copy_state.seldef.next cv_cs))
                       (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs))
                    (cv_add (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) (cv$Num 1))))))
      (cv_word_copy_empty_eq (cv$Num 0)) -/
def cv_word_copy_set_store_eq (cv_cs : cv) (cv_s : cv) (cv_y : cv) : cv :=
  cv_if (cv_reg_alloc_is_alloc_var cv_y)
    (let cv0 :=
      let cv0 := cv_lookup cv_y (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs);
      cv_if (cv_ispair cv0)
        (cv_if (cv_eq (cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)) (cv.Num 0))
          (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv0)))
        (cv.Num 0);
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair cv_cs)
        (cv.Pair (cv_fst cv_cs)
          (cv.Pair (cv_fst (cv_snd cv_cs))
            (cv.Pair
              (cv.Pair (cv.Pair cv_s (cv_snd cv0))
                (cv_word_copy_recordtype.copy_state.seldef.store_to_eq
                  (cv.Pair (cv_fst cv_cs)
                    (cv.Pair (cv_fst (cv_snd cv_cs))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_cs))) (cv_snd (cv_snd (cv_snd cv_cs))))))))
              (cv_snd (cv_snd (cv_snd cv_cs))))))
        (cv.Num 0))
      (cv.Pair
        (cv_insert cv_y (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
          (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs))
        (cv.Pair
          (cv_insert (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) cv_y
            (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
          (cv.Pair
            (cv.Pair (cv.Pair cv_s (cv_word_copy_recordtype.copy_state.seldef.next cv_cs))
              (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs))
            (cv_add (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) (cv.Num 1))))))
    (cv_word_copy_empty_eq (cv.Num 0))

/- HOL4: ∀cv_cs cv_x cv_y.
    cv_word_copy_set_eq cv_cs cv_x cv_y =
    cv_if (cv_if (cv_reg_alloc_is_alloc_var cv_x) (cv_reg_alloc_is_alloc_var cv_y) (cv$Num 0))
      (let
         cv0 =
           (let
              cv0 = cv_lookup cv_y (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
            in
              cv_if (cv_ispair cv0)
                (cv_if
                   (cv_eq (cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)) (cv$Num 0))
                   (cv$Num 0) (cv$Pair (cv$Num 1) (cv_snd cv0))) (cv$Num 0))
       in
         cv_if (cv_ispair cv0)
           (cv$Pair (cv_insert cv_x (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs))
              (cv$Pair (cv_insert (cv_snd cv0) cv_x (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
                 (cv$Pair (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs)
                    (cv_word_copy_recordtype.copy_state.seldef.next cv_cs))))
           (cv$Pair
              (cv_insert cv_x (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
                 (cv_insert cv_y (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
                    (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)))
              (cv$Pair
                 (cv_insert (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) cv_x
                    (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
                 (cv$Pair (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs)
                    (cv_add (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) (cv$Num 1)))))) cv_cs -/
def cv_word_copy_set_eq (cv_cs : cv) (cv_x : cv) (cv_y : cv) : cv :=
  cv_if (cv_if (cv_reg_alloc_is_alloc_var cv_x) (cv_reg_alloc_is_alloc_var cv_y) (cv.Num 0))
    (let cv0 :=
      let cv0 := cv_lookup cv_y (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs);
      cv_if (cv_ispair cv0)
        (cv_if (cv_eq (cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)) (cv.Num 0))
          (cv.Num 0) (cv.Pair (cv.Num 1) (cv_snd cv0)))
        (cv.Num 0);
    cv_if (cv_ispair cv0)
      (cv.Pair (cv_insert cv_x (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs))
        (cv.Pair (cv_insert (cv_snd cv0) cv_x (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
          (cv.Pair (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs)
            (cv_word_copy_recordtype.copy_state.seldef.next cv_cs))))
      (cv.Pair
        (cv_insert cv_x (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
          (cv_insert cv_y (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
            (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)))
        (cv.Pair
          (cv_insert (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) cv_x
            (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs))
          (cv.Pair (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs)
            (cv_add (cv_word_copy_recordtype.copy_state.seldef.next cv_cs) (cv.Num 1))))))
    cv_cs

/- HOL4: ∀cv_cs cv_v.
    cv_word_copy_remove_eq cv_cs cv_v =
    (let
       cv0 = cv_lookup cv_v (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
     in
       cv_if (cv_ispair cv0) (cv_word_copy_empty_eq (cv$Num 0)) cv_cs) -/
def cv_word_copy_remove_eq (cv_cs : cv) (cv_v : cv) : cv :=
  let cv0 := cv_lookup cv_v (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs);
  cv_if (cv_ispair cv0) (cv_word_copy_empty_eq (cv.Num 0)) cv_cs

/- HOL4: ∀cv_cs cv_v.
    cv_word_copy_remove_eqs cv_cs cv_v =
    cv_if (cv_ispair cv_v) (cv_word_copy_remove_eqs (cv_word_copy_remove_eq cv_cs (cv_fst cv_v)) (cv_snd cv_v)) cv_cs -/
def cv_word_copy_remove_eqs (cv_cs : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_word_copy_remove_eqs (cv_word_copy_remove_eq cv_cs (cv_fst cv_v)) (cv_snd cv_v)) cv_cs

/- HOL4: ∀cv_cs cv_ds.
    cv_word_copy_merge_eqs cv_cs cv_ds =
    cv$Pair
      (cv_sptree_inter_eq (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
         (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_ds))
      (cv$Pair
         (cv_sptree_inter_eq (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)
            (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_ds))
         (cv$Pair
            (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs) cv_ds
               cv_cs)
            (cv_max (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
               (cv_word_copy_recordtype.copy_state.seldef.next cv_ds)))) -/
def cv_word_copy_merge_eqs (cv_cs : cv) (cv_ds : cv) : cv :=
  cv.Pair
    (cv_sptree_inter_eq (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_cs)
      (cv_word_copy_recordtype.copy_state.seldef.to_eq cv_ds))
    (cv.Pair
      (cv_sptree_inter_eq (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)
        (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_ds))
      (cv.Pair
        (cv_FILTER_lam_pair_CASE_lam_lam___3 (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs) cv_ds cv_cs)
        (cv_max (cv_word_copy_recordtype.copy_state.seldef.next cv_cs)
          (cv_word_copy_recordtype.copy_state.seldef.next cv_ds))))

/- HOL4: ∀cv_cs cv_s.
    cv_word_copy_lookup_store_eq cv_cs cv_s =
    (let
       cv0 = cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs) cv_s
     in
       cv_if (cv_ispair cv0)
         (let
            cv1 = cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs)
          in
            cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_copy_lookup_store_eq (cv_cs : cv) (cv_s : cv) : cv :=
  let cv0 := cv_ALOOKUP (cv_word_copy_recordtype.copy_state.seldef.store_to_eq cv_cs) cv_s;
  cv_if (cv_ispair cv0)
    (let cv1 := cv_lookup (cv_snd cv0) (cv_word_copy_recordtype.copy_state.seldef.from_eq cv_cs);
    cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_snd cv1)) (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_cs cv_vi.
    cv_word_copy_lookup_eq_imm cv_cs cv_vi =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_vi)) cv_vi
      (cv_if (cv_ispair cv_vi) (cv$Pair (cv$Num 0) (cv_word_copy_lookup_eq cv_cs (cv_snd cv_vi))) (cv$Num 0)) -/
def cv_word_copy_lookup_eq_imm (cv_cs : cv) (cv_vi : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_vi)) cv_vi
    (cv_if (cv_ispair cv_vi) (cv.Pair (cv.Num 0) (cv_word_copy_lookup_eq cv_cs (cv_snd cv_vi))) (cv.Num 0))

/- HOL4: ∀cv_v cv_cs.
    cv_word_copy_copy_prop_inst cv_v cv_cs =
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
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 14)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs))
                     (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                           cv2 =
                             cv_if (cv_eq cv0 cv1)
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Pair cv0 cv1)
                         in
                           cv_if (cv_ispair cv2)
                             (cv$Pair
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv$Num 13)
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst cv2) (cv_snd cv2))))))
                                cv_cs) (cv$Num 0))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 12)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                           (cv_word_copy_remove_eqs cv_cs
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)))))))
                  (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 11)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 10)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 9)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 8)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs))))
               (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 7)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 6)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs))
                     (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs)))
                  (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 3)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))) cv_cs)
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                           (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
                     (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                        (cv$Pair
                           (cv$Pair (cv$Num 2)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                           (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_ispair (cv_snd cv_v))
                           (cv$Pair
                              (cv$Pair (cv$Num 2)
                                 (cv$Pair (cv$Num 4)
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                              (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 7)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 6)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 5)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair cv1 (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))) cv_cs)
                        (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                             (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
               (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv2 =
                             cv_if (cv_eq cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv1
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 9)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair cv0 cv2))))))
                             (cv_word_copy_remove_eqs cv_cs
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
                        (let
                           cv0 =
                             cv_word_copy_remove_eqs cv_cs
                               (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                  (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv2 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv3 =
                             cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v))))
                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 8)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair cv1 (cv$Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                             cv0))
                     (let
                        cv0 =
                          cv_word_copy_remove_eqs cv_cs
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv2 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 =
                          cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 7)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair cv1 (cv$Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          cv0))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_v)))
                     (let
                        cv0 =
                          cv_word_copy_remove_eqs cv_cs
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv2 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 =
                          cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 6)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair cv1 (cv$Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          cv0)
                     (let
                        cv0 =
                          cv_word_copy_remove_eqs cv_cs
                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                               (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv2 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 =
                          cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair cv1 (cv$Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          cv0)))
               (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                     (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                           cv2 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                            (cv$Pair cv0 (cv$Pair cv1 cv2)))))))
                             (cv_word_copy_remove_eqs cv_cs
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)))))
                        (let
                           cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                             (cv_word_copy_remove_eqs cv_cs
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))))))
                     (let
                        cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair cv0 cv1)))))
                          (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
                  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
                     (let
                        cv0 = cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv2 = cv_word_copy_lookup_eq_imm cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                        cv3 =
                          cv_if (cv_eq cv2 (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair cv1 cv3)))))) cv0)
                     (cv_if (cv_ispair (cv_snd cv_v))
                        (let
                           cv0 = cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                           cv1 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv2 = cv_word_copy_lookup_eq_imm cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                           cv3 =
                             cv_if (cv_eq cv2 (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2
                         in
                           cv$Pair
                             (cv$Pair (cv$Num 2)
                                (cv$Pair (cv$Num 2)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair cv1 cv3)))))) cv0)
                        (cv$Num 0)))))
            (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
               (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v)))))) (cv$Pair (cv$Num 0) cv_cs) -/
def cv_word_copy_copy_prop_inst (cv_v : cv) (cv_cs : cv) : cv :=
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
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 14) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  cv_cs))
              (cv_if (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
                let cv2 :=
                  cv_if (cv_eq cv0 cv1)
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Pair cv0 cv1);
                cv_if (cv_ispair cv2)
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 13)
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst cv2) (cv_snd cv2))))))
                    cv_cs)
                  (cv.Num 0))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 12)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eqs cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0)))))))
            (cv_if (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 11) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 10)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs))))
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
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 6)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs))
              (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  cv_cs)))
            (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))))
                  cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
              (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
                (cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 4)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_if (cv_ispair (cv_snd cv_v))
                  (cv.Pair
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                    (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv.Num 0))))))
        (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 7) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs)
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 6) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs)
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 5) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs)
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 4) (cv.Pair cv1 (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  cv_cs)
                (cv.Num 0))))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 2)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Num 0)))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 1)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Num 0))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 3)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair cv0 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Num 0))))))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v)))
          (cv_if (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv2 :=
                  cv_if (cv_eq cv1 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv1;
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 9)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair cv0 cv2))))))
                  (cv_word_copy_remove_eqs cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
                (let cv0 :=
                  cv_word_copy_remove_eqs cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv2 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv3 :=
                  cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                    cv2;
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 8)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair cv1 (cv.Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                  cv0))
              (let cv0 :=
                cv_word_copy_remove_eqs cv_cs
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)));
              let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv2 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 :=
                cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2;
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 7)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair cv1 (cv.Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                cv0))
            (cv_if (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_v)))
              (let cv0 :=
                cv_word_copy_remove_eqs cv_cs
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)));
              let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv2 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 :=
                cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2;
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 6)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair cv1 (cv.Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                cv0)
              (let cv0 :=
                cv_word_copy_remove_eqs cv_cs
                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)));
              let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv2 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 :=
                cv_if (cv_eq cv2 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2;
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 5)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair cv1 (cv.Pair cv3 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                cv0)))
          (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
            (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                let cv2 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 4)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair cv0 (cv.Pair cv1 cv2)))))))
                  (cv_word_copy_remove_eqs cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)))))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 3)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                  (cv_word_copy_remove_eqs cv_cs
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))))))
              (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd (cv_snd cv_v))));
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair cv0 cv1)))))
                (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
            (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
              (let cv0 := cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv2 := cv_word_copy_lookup_eq_imm cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
              let cv3 :=
                cv_if (cv_eq cv2 (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2;
              cv.Pair
                (cv.Pair (cv.Num 2)
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 1)
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair cv1 cv3))))))
                cv0)
              (cv_if (cv_ispair (cv_snd cv_v))
                (let cv0 := cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv2 := cv_word_copy_lookup_eq_imm cv_cs (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))));
                let cv3 :=
                  cv_if (cv_eq cv2 (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv2;
                cv.Pair
                  (cv.Pair (cv.Num 2)
                    (cv.Pair (cv.Num 2)
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair cv1 cv3))))))
                  cv0)
                (cv.Num 0)))))
        (cv.Pair (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v))))))
    (cv.Pair (cv.Num 0) cv_cs)

/- HOL4: ∀cv_v cv_cs.
    cv_word_copy_copy_prop_move cv_v cv_cs =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (let
            cv0 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_fst cv_v));
            cv1 = cv_word_copy_copy_prop_move (cv_snd cv_v) cv_cs
          in
            cv_if (cv_ispair cv1)
              (let
                 cv2 =
                   cv_word_copy_set_eq (cv_word_copy_remove_eq (cv_snd cv1) (cv_fst (cv_fst cv_v)))
                     (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v))
               in
                 cv$Pair (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) cv0) (cv_fst cv1)) cv2) (cv$Num 0)) (cv$Num 0))
      (cv$Pair (cv$Num 0) cv_cs) -/
def cv_word_copy_copy_prop_move (cv_v : cv) (cv_cs : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_fst cv_v));
      let cv1 := cv_word_copy_copy_prop_move (cv_snd cv_v) cv_cs;
      cv_if (cv_ispair cv1)
        (let cv2 :=
          cv_word_copy_set_eq (cv_word_copy_remove_eq (cv_snd cv1) (cv_fst (cv_fst cv_v))) (cv_fst (cv_fst cv_v))
            (cv_snd (cv_fst cv_v));
        cv.Pair (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) cv0) (cv_fst cv1)) cv2)
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) cv_cs)

/- HOL4: ∀cv_exp cv_cs.
    cv_word_copy_copy_prop_share cv_exp cv_cs =
    cv_if (cv_lt (cv$Num 2) (cv_fst cv_exp))
      (cv_if (cv_lt (cv$Num 3) (cv_fst cv_exp))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_exp)) cv_exp
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_exp))) cv_exp
               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_exp))) cv_exp
                  (cv_if (cv_ispair (cv_snd (cv_snd cv_exp)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp))))) cv_exp
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp)))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp))))) cv_exp
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_exp))))
                                 (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))) cv_exp
                                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))) cv_exp
                                       (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_exp))))) cv_exp
                                             (cv$Pair (cv$Num 4)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair
                                                      (cv$Pair (cv$Num 1)
                                                         (cv_word_copy_lookup_eq cv_cs
                                                            (cv_snd (cv_fst (cv_snd (cv_snd cv_exp))))))
                                                      (cv$Pair
                                                         (cv$Pair (cv$Num 0)
                                                            (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                                                         (cv$Num 0)))))) (cv$Num 0)))) cv_exp))
                           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_exp)))) cv_exp (cv$Num 0)))) cv_exp)))) cv_exp)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_exp))
         (cv_if (cv_lt (cv$Num 1) (cv_fst cv_exp)) cv_exp
            (cv$Pair (cv$Num 1) (cv_word_copy_lookup_eq cv_cs (cv_snd cv_exp))))
         (cv_if (cv_ispair cv_exp) cv_exp (cv$Num 0))) -/
def cv_word_copy_copy_prop_share (cv_exp : cv) (cv_cs : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_exp))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_exp))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_exp)) cv_exp
        (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_exp))) cv_exp
          (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_exp))) cv_exp
            (cv_if (cv_ispair (cv_snd (cv_snd cv_exp)))
              (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp))))) cv_exp
                (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp)))))
                  (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_exp))))) cv_exp
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_exp))))
                      (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))) cv_exp
                        (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))) cv_exp
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_exp)))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_exp))))) cv_exp
                              (cv.Pair (cv.Num 4)
                                (cv.Pair (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1)
                                      (cv_word_copy_lookup_eq cv_cs (cv_snd (cv_fst (cv_snd (cv_snd cv_exp))))))
                                    (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_exp))))))
                                      (cv.Num 0))))))
                            (cv.Num 0))))
                      cv_exp))
                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_exp)))) cv_exp (cv.Num 0))))
              cv_exp))))
      cv_exp)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_exp))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_exp)) cv_exp
        (cv.Pair (cv.Num 1) (cv_word_copy_lookup_eq cv_cs (cv_snd cv_exp))))
      (cv_if (cv_ispair cv_exp) cv_exp (cv.Num 0)))

/- HOL4: ∀cv_v cv_cs.
    cv_word_copy_copy_prop_prog cv_v cv_cs =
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
                        (cv_word_copy_empty_eq (cv$Num 0)))
                     (let
                        cv0 = cv_word_copy_copy_prop_share (cv_snd (cv_snd (cv_snd cv_v))) cv_cs
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 24)
                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv0)))
                          (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
                  (cv$Pair
                     (cv$Pair (cv$Num 23)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                     (cv_word_copy_empty_eq (cv$Num 0))))
               (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd cv_v));
                        cv1 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd cv_v))
                      in
                        cv$Pair (cv$Pair (cv$Num 22) (cv$Pair cv0 cv1)) cv_cs)
                     (cv$Pair
                        (cv$Pair (cv$Num 21)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                        (cv_word_copy_empty_eq (cv$Num 0))))
                  (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                     (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v))))))
            (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd cv_v)));
                        cv1 = cv_if (cv_eq cv0 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v))) cv0
                      in
                        cv$Pair
                          (cv$Pair (cv$Num 19)
                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv1)))
                          (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                     (cv$Pair (cv$Pair (cv$Num 17) (cv_snd cv_v)) cv_cs))
                  (cv$Pair (cv$Pair (cv$Num 16) (cv_snd cv_v)) cv_cs))
               (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd cv_v));
                        cv1 = cv_MAP_lookup_eq (cv_snd (cv_snd cv_v)) cv_cs
                      in
                        cv$Pair (cv$Pair (cv$Num 15) (cv$Pair cv0 cv1)) cv_cs)
                     (let cv0 = cv_word_copy_lookup_eq cv_cs (cv_snd cv_v) in cv$Pair (cv$Pair (cv$Num 14) cv0) cv_cs))
                  (cv$Pair
                     (cv$Pair (cv$Num 13)
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                     (cv_word_copy_remove_eqs cv_cs
                        (cv$Pair (cv_fst (cv_snd cv_v))
                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))))))))))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv_word_copy_empty_eq (cv$Num 0)))
                     (let
                        cv0 =
                          cv_word_copy_copy_prop_prog (cv_fst (cv_snd (cv_snd cv_v))) (cv_word_copy_empty_eq (cv$Num 0))
                      in
                        cv_if (cv_ispair cv0)
                          (cv$Pair
                             (cv$Pair (cv$Num 11)
                                (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v))))))
                             (cv_word_copy_empty_eq (cv$Num 0))) (cv$Num 0)))
                  (let
                     cv0 = cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
                     cv1 = cv_word_copy_lookup_eq_imm cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
                     cv2 = cv_word_copy_copy_prop_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                   in
                     cv_if (cv_ispair cv2)
                       (let
                          cv3 = cv_word_copy_copy_prop_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs
                        in
                          cv_if (cv_ispair cv3)
                            (cv$Pair
                               (cv$Pair (cv$Num 10)
                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                     (cv$Pair cv0 (cv$Pair cv1 (cv$Pair (cv_fst cv2) (cv_fst cv3))))))
                               (cv_word_copy_merge_eqs (cv_snd cv2) (cv_snd cv3))) (cv$Num 0)) (cv$Num 0)))
               (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                     (let
                        cv0 = cv_word_copy_copy_prop_prog (cv_fst (cv_snd cv_v)) cv_cs
                      in
                        cv_if (cv_ispair cv0)
                          (let
                             cv1 = cv_word_copy_copy_prop_prog (cv_snd (cv_snd cv_v)) (cv_snd cv0)
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv$Pair (cv$Num 9) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                               (cv$Num 0)) (cv$Num 0))
                     (cv$Pair
                        (cv$Pair (cv$Num 8)
                           (cv$Pair (cv_fst (cv_snd cv_v))
                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv_word_copy_empty_eq (cv$Num 0))))
                  (let
                     cv0 = cv_word_copy_copy_prop_prog (cv_snd cv_v) cv_cs
                   in
                     cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0))))
            (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
               (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv_word_copy_empty_eq (cv$Num 0)))
                     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                           (cv_word_copy_empty_eq (cv$Num 0)))
                        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                           (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                              (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                 (cv_word_copy_empty_eq (cv$Num 0)))
                              (let
                                 cv0 = cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd cv_v)))
                               in
                                 cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 1) cv0)))
                                   (cv_word_copy_set_store_eq cv_cs (cv_fst (cv_snd cv_v))
                                      (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                              (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                                 (cv_word_copy_empty_eq (cv$Num 0))) (cv$Num 0)))))
                  (let
                     cv0 = cv_word_copy_lookup_store_eq cv_cs (cv_snd (cv_snd cv_v))
                   in
                     cv_if (cv_ispair cv0)
                       (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_snd cv0) (cv_fst (cv_snd cv_v))))
                          (let
                             cv1 =
                               cv_word_copy_copy_prop_move
                                 (cv$Pair (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0)) (cv$Num 0)) cv_cs
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv_fst cv1))) (cv_snd cv1)) (cv$Num 0))
                          (cv$Pair (cv$Num 0) cv_cs))
                       (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                          (cv_word_copy_set_store_eq (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v)))
                             (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd cv_v))))))
               (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
                  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                     (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv_word_copy_empty_eq (cv$Num 0))) (cv_word_copy_copy_prop_inst (cv_snd cv_v) cv_cs))
                  (let
                     cv0 = cv_map_fst (cv_snd (cv_snd cv_v));
                     cv1 = cv_map_snd (cv_snd (cv_snd cv_v))
                   in
                     cv_if (cv_EVERY_lam___IN_LIST_TO_SET cv0 cv1)
                       (let
                          cv2 = cv_word_copy_copy_prop_move (cv_snd (cv_snd cv_v)) cv_cs
                        in
                          cv_if (cv_ispair cv2)
                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_fst cv2))) (cv_snd cv2))
                            (cv$Num 0))
                       (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                          (cv_word_copy_empty_eq (cv$Num 0))))))))
      (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 18) cv_cs) (cv$Pair (cv$Num 0) cv_cs)) -/
def cv_word_copy_copy_prop_prog : cv → cv → cv
  | cv_v, cv_cs =>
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
                  (cv_word_copy_empty_eq (cv.Num 0)))
                (let cv0 := cv_word_copy_copy_prop_share (cv_snd (cv_snd (cv_snd cv_v))) cv_cs;
                cv.Pair
                  (cv.Pair (cv.Num 24) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv0)))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v))))))
              (cv.Pair
                (cv.Pair (cv.Num 23)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                (cv_word_copy_empty_eq (cv.Num 0))))
            (cv_if (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 21) (cv_fst cv_v))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd cv_v));
                let cv1 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd cv_v));
                cv.Pair (cv.Pair (cv.Num 22) (cv.Pair cv0 cv1)) cv_cs)
                (cv.Pair
                  (cv.Pair (cv.Num 21)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                  (cv_word_copy_empty_eq (cv.Num 0))))
              (cv.Pair (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v))))))
          (cv_if (cv_lt (cv.Num 15) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 17) (cv_fst cv_v))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd cv_v)));
                let cv1 := cv_if (cv_eq cv0 (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v))) cv0;
                cv.Pair
                  (cv.Pair (cv.Num 19) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv1)))
                  (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Pair (cv.Pair (cv.Num 17) (cv_snd cv_v)) cv_cs))
              (cv.Pair (cv.Pair (cv.Num 16) (cv_snd cv_v)) cv_cs))
            (cv_if (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 14) (cv_fst cv_v))
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd cv_v));
                let cv1 := cv_MAP_lookup_eq (cv_snd (cv_snd cv_v)) cv_cs;
                cv.Pair (cv.Pair (cv.Num 15) (cv.Pair cv0 cv1)) cv_cs)
                (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_snd cv_v);
                cv.Pair (cv.Pair (cv.Num 14) cv0) cv_cs))
              (cv.Pair
                (cv.Pair (cv.Num 13)
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                (cv_word_copy_remove_eqs cv_cs
                  (cv.Pair (cv_fst (cv_snd cv_v))
                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)))))))))
      else
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
                cv.Pair (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_word_copy_empty_eq (cv.Num 0))
              else
                let cv0 := cv_word_copy_copy_prop_prog (cv_fst (cv_snd (cv_snd cv_v))) (cv_word_copy_empty_eq (cv.Num 0));
                cv_if (cv_ispair cv0)
                  (cv.Pair
                    (cv.Pair (cv.Num 11)
                      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst cv0) (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_word_copy_empty_eq (cv.Num 0)))
                  (cv.Num 0)
            else
              let cv0 := cv_word_copy_lookup_eq cv_cs (cv_fst (cv_snd (cv_snd cv_v)));
              let cv1 := cv_word_copy_lookup_eq_imm cv_cs (cv_fst (cv_snd (cv_snd (cv_snd cv_v))));
              let cv2 := cv_word_copy_copy_prop_prog (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
              if h : c2b (cv_ispair cv2) then
                let cv3 := cv_word_copy_copy_prop_prog (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_cs;
                cv_if (cv_ispair cv3)
                  (cv.Pair
                    (cv.Pair (cv.Num 10)
                      (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv0 (cv.Pair cv1 (cv.Pair (cv_fst cv2) (cv_fst cv3))))))
                    (cv_word_copy_merge_eqs (cv_snd cv2) (cv_snd cv3)))
                  (cv.Num 0)
              else cv.Num 0
          else
            if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
              if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
                let cv0 := cv_word_copy_copy_prop_prog (cv_fst (cv_snd cv_v)) cv_cs;
                if h : c2b (cv_ispair cv0) then
                  let cv1 := cv_word_copy_copy_prop_prog (cv_snd (cv_snd cv_v)) (cv_snd cv0);
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 9) (cv.Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0)
                else cv.Num 0
              else
                cv.Pair
                  (cv.Pair (cv.Num 8)
                    (cv.Pair (cv_fst (cv_snd cv_v))
                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v)))
                        (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (cv_word_copy_empty_eq (cv.Num 0))
            else
              let cv0 := cv_word_copy_copy_prop_prog (cv_snd cv_v) cv_cs;
              cv_if (cv_ispair cv0) (cv.Pair (cv.Pair (cv.Num 7) (cv_fst cv0)) (cv_snd cv0)) (cv.Num 0)
        else
          cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 5) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_word_copy_empty_eq (cv.Num 0)))
                (cv_if (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                    (cv_word_copy_empty_eq (cv.Num 0)))
                  (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv_word_copy_empty_eq (cv.Num 0)))
                      (let cv0 := cv_word_copy_lookup_eq cv_cs (cv_snd (cv_snd (cv_snd cv_v)));
                      cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 1) cv0)))
                        (cv_word_copy_set_store_eq cv_cs (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                        (cv_word_copy_empty_eq (cv.Num 0)))
                      (cv.Num 0)))))
              (let cv0 := cv_word_copy_lookup_store_eq cv_cs (cv_snd (cv_snd cv_v));
              cv_if (cv_ispair cv0)
                (cv_if (cv_sub (cv.Num 1) (cv_eq (cv_snd cv0) (cv_fst (cv_snd cv_v))))
                  (let cv1 :=
                    cv_word_copy_copy_prop_move (cv.Pair (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0)) (cv.Num 0)) cv_cs;
                  cv_if (cv_ispair cv1) (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv_fst cv1))) (cv_snd cv1))
                    (cv.Num 0))
                  (cv.Pair (cv.Num 0) cv_cs))
                (cv.Pair (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_word_copy_set_store_eq (cv_word_copy_remove_eq cv_cs (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))
                    (cv_fst (cv_snd cv_v))))))
            (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
                (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_word_copy_empty_eq (cv.Num 0)))
                (cv_word_copy_copy_prop_inst (cv_snd cv_v) cv_cs))
              (let cv0 := cv_map_fst (cv_snd (cv_snd cv_v));
              let cv1 := cv_map_snd (cv_snd (cv_snd cv_v));
              cv_if (cv_EVERY_lam___IN_LIST_TO_SET cv0 cv1)
                (let cv2 := cv_word_copy_copy_prop_move (cv_snd (cv_snd cv_v)) cv_cs;
                cv_if (cv_ispair cv2)
                  (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_fst cv2))) (cv_snd cv2)) (cv.Num 0))
                (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                  (cv_word_copy_empty_eq (cv.Num 0)))))
    else cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 18) cv_cs) (cv.Pair (cv.Num 0) cv_cs)
  termination_by v _ => sizeOf v
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_e. cv_word_copy_copy_prop cv_e = cv_fst (cv_word_copy_copy_prop_prog cv_e (cv_word_copy_empty_eq (cv$Num 0))) -/
def cv_word_copy_copy_prop (cv_e : cv) : cv :=
  cv_fst (cv_word_copy_copy_prop_prog cv_e (cv_word_copy_empty_eq (cv.Num 0)))

/- HOL4: ∀cv_t cv_v.
    cv_word_alloc_option_lookup cv_t cv_v =
    (let cv0 = cv_lookup cv_v cv_t in cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Num 0)) -/
def cv_word_alloc_option_lookup (cv_t : cv) (cv_v : cv) : cv :=
  let cv0 := cv_lookup cv_v cv_t;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Num 0)

/- HOL4: ∀cv_v cv_t.
    cv_word_alloc_numset_list_insert cv_v cv_t =
    cv_if (cv_ispair cv_v) (cv_insert (cv_fst cv_v) (cv$Num 0) (cv_word_alloc_numset_list_insert (cv_snd cv_v) cv_t))
      cv_t -/
def cv_word_alloc_numset_list_insert (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_insert (cv_fst cv_v) (cv.Num 0) (cv_word_alloc_numset_list_insert (cv_snd cv_v) cv_t)) cv_t

/- HOL4: ∀cv_v cv_ssa cv_na.
    cv_word_alloc_next_var_rename cv_v cv_ssa cv_na =
    cv$Pair cv_na (cv$Pair (cv_insert cv_v cv_na cv_ssa) (cv_add cv_na (cv$Num 4))) -/
def cv_word_alloc_next_var_rename (cv_v : cv) (cv_ssa : cv) (cv_na : cv) : cv :=
  cv.Pair cv_na (cv.Pair (cv_insert cv_v cv_na cv_ssa) (cv_add cv_na (cv.Num 4)))

/- HOL4: ∀cv_v cv_ssa cv_na.
    cv_word_alloc_list_next_var_rename cv_v cv_ssa cv_na =
    cv_if (cv_ispair cv_v)
      (let
         cv0 = cv_word_alloc_next_var_rename (cv_fst cv_v) cv_ssa cv_na
       in
         cv_if (cv_ispair cv0)
           (cv_if (cv_ispair (cv_snd cv0))
              (let
                 cv1 = cv_word_alloc_list_next_var_rename (cv_snd cv_v) (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0))
               in
                 cv_if (cv_ispair cv1)
                   (cv_if (cv_ispair (cv_snd cv1))
                      (cv$Pair (cv$Pair (cv_fst cv0) (cv_fst cv1)) (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
                      (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair cv_ssa cv_na)) -/
def cv_word_alloc_list_next_var_rename (cv_v : cv) (cv_ssa : cv) (cv_na : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (let cv0 := cv_word_alloc_next_var_rename (cv_fst cv_v) cv_ssa cv_na;
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_snd cv0))
        (let cv1 := cv_word_alloc_list_next_var_rename (cv_snd cv_v) (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0));
        cv_if (cv_ispair cv1)
          (cv_if (cv_ispair (cv_snd cv1))
            (cv.Pair (cv.Pair (cv_fst cv0) (cv_fst cv1)) (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Pair (cv.Num 0) (cv.Pair cv_ssa cv_na))

/- HOL4: ∀cv_t1 cv_t2. cv_word_alloc_heu_merge_call cv_t1 cv_t2 = cv_union cv_t1 cv_t2 -/
def cv_word_alloc_heu_merge_call (cv_t1 : cv) (cv_t2 : cv) : cv := cv_union cv_t1 cv_t2

/- HOL4: ∀cv_t1 cv_t2.
    cv_word_alloc_heu_max_all cv_t1 cv_t2 =
    (let cv0 = cv_difference cv_t1 cv_t2 in cv_union cv0 (cv_mapi_lam_lam_LET_lam_option_CA cv_t2 cv_t1)) -/
def cv_word_alloc_heu_max_all (cv_t1 : cv) (cv_t2 : cv) : cv :=
  let cv0 := cv_difference cv_t1 cv_t2;
  cv_union cv0 (cv_mapi_lam_lam_LET_lam_option_CA cv_t2 cv_t1)

/- HOL4: ∀cv_v cv_istail.
    cv_word_alloc_get_spillcost cv_v cv_istail =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
               (cv_mul
                  (cv_add
                     (cv_add
                        (cv_add (cv_add (cv_fst cv_v) (cv_mul (cv$Num 2) (cv_fst (cv_snd cv_v))))
                           (cv_mul (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v)))))
                        (cv_mul (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                     (cv_mul (cv$Num 4) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv_if cv_istail (cv$Num 5) (cv$Num 1))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_word_alloc_get_spillcost (cv_v : cv) (cv_istail : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_mul
            (cv_add
              (cv_add
                (cv_add (cv_add (cv_fst cv_v) (cv_mul (cv.Num 2) (cv_fst (cv_snd cv_v))))
                  (cv_mul (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_mul (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
              (cv_mul (cv.Num 4) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
            (cv_if cv_istail (cv.Num 5) (cv.Num 1)))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: (∀cv_v.
     cv_word_alloc_get_live_exp cv_v =
     cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
             (cv_union (cv_word_alloc_get_live_exp (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_word_alloc_get_live_exp (cv_snd (cv_snd (cv_snd cv_v))))) (cv_get_live_exps (cv_snd (cv_snd cv_v))))
          (cv_word_alloc_get_live_exp (cv_snd cv_v)))
       (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv_insert (cv_snd cv_v) (cv$Num 0) (cv$Num 0))) (cv$Num 0))) ∧
  ∀cv_v.
    cv_get_live_exps cv_v =
    cv_if (cv_ispair cv_v) (cv_union (cv_word_alloc_get_live_exp (cv_fst cv_v)) (cv_get_live_exps (cv_snd cv_v)))
      (cv$Num 0) -/
mutual
def cv_word_alloc_get_live_exp (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_union (cv_word_alloc_get_live_exp (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_word_alloc_get_live_exp (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv_get_live_exps (cv_snd (cv_snd cv_v))))
      (cv_word_alloc_get_live_exp (cv_snd cv_v)))
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv_insert (cv_snd cv_v) (cv.Num 0) (cv.Num 0))) (cv.Num 0))
def cv_get_live_exps (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_union (cv_word_alloc_get_live_exp (cv_fst cv_v)) (cv_get_live_exps (cv_snd cv_v)))
    (cv.Num 0)
end

/- HOL4: ∀cv_spillcost cv_v.
    cv_word_alloc_get_coalescecost cv_spillcost cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_snd cv_v))
         (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
            (let
               cv0 =
                 cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_spillcost) (cv$Num 0)) (cv$Num 0) (cv$Num 1);
               cv1 =
                 cv_if (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd cv_v))) cv_spillcost) (cv$Num 0)) (cv$Num 0) (cv$Num 1)
             in
               cv$Pair
                 (cv_mul (cv_fst cv_v)
                    (cv_add (cv_add (cv_mul (cv$Num 10) (cv_add (cv_fst (cv_snd cv_v)) (cv$Num 1))) cv0) cv1))
                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
      (cv$Num 0) -/
def cv_word_alloc_get_coalescecost (cv_spillcost : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_snd cv_v))
      (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (let cv0 :=
          cv_if (cv_eq (cv_lookup (cv_fst (cv_snd (cv_snd cv_v))) cv_spillcost) (cv.Num 0)) (cv.Num 0) (cv.Num 1);
        let cv1 :=
          cv_if (cv_eq (cv_lookup (cv_snd (cv_snd (cv_snd cv_v))) cv_spillcost) (cv.Num 0)) (cv.Num 0) (cv.Num 1);
        cv.Pair
          (cv_mul (cv_fst cv_v)
            (cv_add (cv_add (cv_mul (cv.Num 10) (cv_add (cv_fst (cv_snd cv_v)) (cv.Num 1))) cv0) cv1))
          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_col. cv_word_alloc_every_even_colour cv_col = cv_EVERY_lam_pair_CASE_lam_lam_CO (cv_toAList cv_col) -/
def cv_word_alloc_every_even_colour (cv_col : cv) : cv :=
  cv_EVERY_lam_pair_CASE_lam_lam_CO (cv_toAList cv_col)

/- HOL4: ∀cv_arg. cv_word_alloc_even_list cv_arg = cv_genlist_0_lam___2 cv_arg (cv$Num 0) -/
def cv_word_alloc_even_list (cv_arg : cv) : cv := cv_genlist_0_lam___2 cv_arg (cv.Num 0)

/- HOL4: ∀cv_n. cv_arithmetic_DIV2 cv_n = cv_div cv_n (cv$Num 2) -/
def cv_arithmetic_DIV2 (cv_n : cv) : cv := cv_div cv_n (cv.Num 2)
theorem cv_arithmetic_DIV2_le (n : cv) : c2n (cv_arithmetic_DIV2 n) = c2n n / 2 := by cases n <;> simp [cv_arithmetic_DIV2, cv_div, c2n]

/- HOL4: ∀cv_negate cv_v0 cv_v cv_acc.
    cv_merge_tail_canonize cv_negate cv_v0 cv_v cv_acc =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_fst (cv_fst cv0)))
               (cv_if (cv_ispair (cv_snd (cv_fst (cv_fst cv0))))
                  (cv_if (cv_ispair (cv_snd cv0))
                     (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                        (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                           (cv_if
                              (cv_sub (cv$Num 1)
                                 (cv_eq
                                    (cv_if
                                       (cv_eq (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                                          (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                       (cv_if
                                          (cv_eq (cv_snd (cv_snd (cv_fst (cv_fst cv0))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                                          (cv_lt (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))))
                                          (cv_lt (cv_snd (cv_snd (cv_fst (cv_fst cv0))))
                                             (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                       (cv_lt (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                                          (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))) cv_negate))
                              (cv_merge_tail_canonize cv_negate (cv_snd (cv_fst cv0))
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0))))
                                          (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))) (cv_snd (cv_snd cv0)))
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                                          (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))) cv_acc))
                              (cv_merge_tail_canonize cv_negate
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst (cv_fst cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0))))
                                          (cv_snd (cv_snd (cv_fst (cv_fst cv0)))))) (cv_snd (cv_fst cv0)))
                                 (cv_snd (cv_snd cv0))
                                 (cv$Pair
                                    (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0))))
                                          (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))) cv_acc))) (cv$Num 0)) (cv$Num 0))
                     (cv_REV
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_fst (cv_fst cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                           (cv_snd (cv_fst cv0))) cv_acc)) (cv$Num 0)) (cv$Num 0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                     (cv_REV
                        (cv$Pair
                           (cv$Pair (cv_fst (cv_fst (cv_snd cv0)))
                              (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                           (cv_snd (cv_snd cv0))) cv_acc) (cv$Num 0)) (cv$Num 0)) cv_acc)) (cv$Num 0)) -/
set_option maxHeartbeats 4000000/-- the loop of `cv_merge_tail_canonize`: the next arguments, or the result -/
def run_cv_merge_tail_canonize : (cv × cv × cv × cv) → (cv × cv × cv × cv) ⊕ cv
  | (cv_negate, cv_v0, cv_v, cv_acc) =>
    let cv0 := cv.Pair cv_v0 cv_v
    if c2b (cv_ispair cv0) then
      if c2b (cv_ispair (cv_fst cv0)) then
        if c2b (cv_ispair (cv_fst (cv_fst cv0))) then
          if c2b (cv_ispair (cv_snd (cv_fst (cv_fst cv0)))) then
            if c2b (cv_ispair (cv_snd cv0)) then
              if c2b (cv_ispair (cv_fst (cv_snd cv0))) then
                if c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv0)))) then
                  if c2b (cv_sub (cv.Num 1)
                            (cv_eq
                              (cv_if (cv_eq (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_fst (cv_snd (cv_fst (cv_snd cv0)))))
                                (cv_if (cv_eq (cv_snd (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0)))))
                                  (cv_lt (cv_fst (cv_fst (cv_fst cv0))) (cv_fst (cv_fst (cv_snd cv0))))
                                  (cv_lt (cv_snd (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                                (cv_lt (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_fst (cv_snd (cv_fst (cv_snd cv0))))))
                              cv_negate)) then
                    .inl (cv_negate, cv_snd (cv_fst cv0), cv.Pair
  (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
  (cv_snd (cv_snd cv0)), cv.Pair
  (cv.Pair (cv_fst (cv_fst (cv_fst cv0)))
    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
  cv_acc)
                  else
                    .inl (cv_negate, cv.Pair
  (cv.Pair (cv_fst (cv_fst (cv_fst cv0)))
    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
  (cv_snd (cv_fst cv0)), cv_snd (cv_snd cv0), cv.Pair
  (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
    (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
  cv_acc)
                else
                  .inr (cv.Num 0)
              else
                .inr (cv.Num 0)
            else
              .inr (cv_REV
                      (cv.Pair
                        (cv.Pair (cv_fst (cv_fst (cv_fst cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_fst cv0)))) (cv_snd (cv_snd (cv_fst (cv_fst cv0))))))
                        (cv_snd (cv_fst cv0)))
                      cv_acc)
          else
            .inr (cv.Num 0)
        else
          .inr (cv.Num 0)
      else
        .inr (cv_if (cv_ispair (cv_snd cv0))
                (cv_if (cv_ispair (cv_fst (cv_snd cv0)))
                  (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv0))))
                    (cv_REV
                      (cv.Pair
                        (cv.Pair (cv_fst (cv_fst (cv_snd cv0)))
                          (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv0)))) (cv_snd (cv_snd (cv_fst (cv_snd cv0))))))
                        (cv_snd (cv_snd cv0)))
                      cv_acc)
                    (cv.Num 0))
                  (cv.Num 0))
                cv_acc)
    else
      .inr (cv.Num 0)
def cv_merge_tail_canonize (cv_negate cv_v0 cv_v cv_acc : cv) : cv := TAILREC run_cv_merge_tail_canonize (cv_negate, cv_v0, cv_v, cv_acc)

/- HOL4: ∀cv_v6 cv_negate cv_l.
    cv_mergesortN_tail_canonize cv_negate cv_v6 cv_l =
    cv_if (cv_lt (cv$Num 0) cv_v6)
      (cv_if (cv_eq cv_v6 (cv$Num 1)) (cv_if (cv_ispair cv_l) (cv$Pair (cv_fst cv_l) (cv$Num 0)) (cv$Num 0))
         (cv_if (cv_eq cv_v6 (cv$Num 2))
            (cv_if (cv_ispair cv_l)
               (cv_if (cv_ispair (cv_snd cv_l))
                  (cv_sort2_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd cv_l)) (cv_fst cv_l) cv_negate)
                  (cv$Pair (cv_fst cv_l) (cv$Num 0))) (cv$Num 0))
            (cv_if (cv_eq cv_v6 (cv$Num 3))
               (cv_if (cv_ispair cv_l)
                  (cv_if (cv_ispair (cv_snd cv_l))
                     (cv_if (cv_ispair (cv_snd (cv_snd cv_l)))
                        (cv_sort3_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd (cv_snd cv_l))) (cv_fst (cv_snd cv_l))
                           (cv_fst cv_l) cv_negate)
                        (cv_sort2_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd cv_l)) (cv_fst cv_l) cv_negate))
                     (cv$Pair (cv_fst cv_l) (cv$Num 0))) (cv$Num 0))
               (let
                  cv0 = cv_arithmetic_DIV2 cv_v6;
                  cv1 = cv_sub (cv$Num 1) cv_negate
                in
                  cv_merge_tail_canonize cv1 (cv_mergesortN_tail_canonize cv1 (cv_arithmetic_DIV2 cv_v6) cv_l)
                    (cv_mergesortN_tail_canonize cv1 (cv_sub cv_v6 cv0) (cv_DROP cv0 cv_l)) (cv$Num 0))))) (cv$Num 0) -/
def cv_mergesortN_tail_canonize : cv → cv → cv → cv
  | cv_negate, cv_v6, cv_l =>
    if h : c2b (cv_lt (cv.Num 0) cv_v6) then
      if h : c2b (cv_eq cv_v6 (cv.Num 1)) then cv_if (cv_ispair cv_l) (cv.Pair (cv_fst cv_l) (cv.Num 0)) (cv.Num 0)
      else
        if h : c2b (cv_eq cv_v6 (cv.Num 2)) then
          cv_if (cv_ispair cv_l)
            (cv_if (cv_ispair (cv_snd cv_l))
              (cv_sort2_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd cv_l)) (cv_fst cv_l) cv_negate)
              (cv.Pair (cv_fst cv_l) (cv.Num 0)))
            (cv.Num 0)
        else
          if h : c2b (cv_eq cv_v6 (cv.Num 3)) then
            cv_if (cv_ispair cv_l)
              (cv_if (cv_ispair (cv_snd cv_l))
                (cv_if (cv_ispair (cv_snd (cv_snd cv_l)))
                  (cv_sort3_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd (cv_snd cv_l))) (cv_fst (cv_snd cv_l)) (cv_fst cv_l)
                    cv_negate)
                  (cv_sort2_tail_lam_lam_pair_CASE_l (cv_fst (cv_snd cv_l)) (cv_fst cv_l) cv_negate))
                (cv.Pair (cv_fst cv_l) (cv.Num 0)))
              (cv.Num 0)
          else
            let cv0 := cv_arithmetic_DIV2 cv_v6;
            let cv1 := cv_sub (cv.Num 1) cv_negate;
            cv_merge_tail_canonize cv1 (cv_mergesortN_tail_canonize cv1 (cv_arithmetic_DIV2 cv_v6) cv_l)
              (cv_mergesortN_tail_canonize cv1 (cv_sub cv_v6 cv0) (cv_DROP cv0 cv_l)) (cv.Num 0)
    else cv.Num 0
  termination_by _ v6 _ => c2n v6
  decreasing_by all_goals decreasing_with cv_less

/- HOL4: ∀cv_ls. cv_sort_canonize cv_ls = cv_mergesortN_tail_canonize (cv$Num 0) (cv_LENGTH cv_ls) cv_ls -/
def cv_sort_canonize (cv_ls : cv) : cv := cv_mergesortN_tail_canonize (cv.Num 0) (cv_LENGTH cv_ls) cv_ls

/- HOL4: ∀cv_curp cv_curm cv_ctr cv_v cv_acc.
    cv_word_alloc_canonize_moves_aux cv_curp cv_curm cv_ctr cv_v cv_acc =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_eq cv_curm (cv_snd (cv_fst cv_v)))
            (cv_word_alloc_canonize_moves_aux (cv_max cv_curp (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v))
               (cv_add cv_ctr (cv$Num 1)) (cv_snd cv_v) cv_acc)
            (cv_word_alloc_canonize_moves_aux (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv$Num 1) (cv_snd cv_v)
               (cv$Pair (cv$Pair cv_ctr (cv$Pair cv_curp cv_curm)) cv_acc))) (cv$Num 0))
      (cv$Pair (cv$Pair cv_ctr (cv$Pair cv_curp cv_curm)) cv_acc) -/
def cv_word_alloc_canonize_moves_aux (cv_curp : cv) (cv_curm : cv) (cv_ctr : cv) (cv_v : cv) (cv_acc : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_eq cv_curm (cv_snd (cv_fst cv_v)))
        (cv_word_alloc_canonize_moves_aux (cv_max cv_curp (cv_fst (cv_fst cv_v))) (cv_snd (cv_fst cv_v))
          (cv_add cv_ctr (cv.Num 1)) (cv_snd cv_v) cv_acc)
        (cv_word_alloc_canonize_moves_aux (cv_fst (cv_fst cv_v)) (cv_snd (cv_fst cv_v)) (cv.Num 1) (cv_snd cv_v)
          (cv.Pair (cv.Pair cv_ctr (cv.Pair cv_curp cv_curm)) cv_acc)))
      (cv.Num 0))
    (cv.Pair (cv.Pair cv_ctr (cv.Pair cv_curp cv_curm)) cv_acc)

/- HOL4: ∀cv_ls.
    cv_word_alloc_canonize_moves cv_ls =
    (let
       cv0 = cv_MAP_lam_pair_CASE_lam_lam_pair' cv_ls;
       cv1 = cv_sort_canonize cv0
     in
       cv_if (cv_ispair cv1)
         (cv_if (cv_ispair (cv_fst cv1))
            (cv_word_alloc_canonize_moves_aux (cv_fst (cv_fst cv1)) (cv_snd (cv_fst cv1)) (cv$Num 1) (cv_snd cv1)
               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_alloc_canonize_moves (cv_ls : cv) : cv :=
  let cv0 := cv_MAP_lam_pair_CASE_lam_lam_pair' cv_ls;
  let cv1 := cv_sort_canonize cv0;
  cv_if (cv_ispair cv1)
    (cv_if (cv_ispair (cv_fst cv1))
      (cv_word_alloc_canonize_moves_aux (cv_fst (cv_fst cv1)) (cv_snd (cv_fst cv1)) (cv.Num 1) (cv_snd cv1) (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀x_v. sum_enc_list_enc_prod_enc_num_ x_v = sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) x_v -/
def sum_enc_list_enc_prod_enc_num_ (x_v : List (Nat × Nat) ⊕ spt Nat) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__8 x_v =
    sum_enc (list_enc (prod_enc num_enc clos_known_val_approx_enc)) (spt_enc'' clos_known_val_approx_enc) x_v -/
def sum_enc_list_enc_prod_enc_num__8 (x_v : List (Nat × val_approx) ⊕ spt val_approx) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc clos_known_val_approx_enc)) (spt_enc'' clos_known_val_approx_enc) x_v

/- HOL4: ∀x_v. sum_enc_list_enc_prod_enc_num__7 x_v = sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) x_v -/
def sum_enc_list_enc_prod_enc_num__7 (x_v : List (Nat × Unit) ⊕ spt Unit) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__6 x_v =
    sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc))) (spt_enc'' (prod_enc num_enc bvl_exp_enc)) x_v -/
def sum_enc_list_enc_prod_enc_num__6 (x_v : List (Nat × Nat × bvl.exp) ⊕ spt (Nat × bvl.exp)) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc))) (spt_enc'' (prod_enc num_enc bvl_exp_enc)) x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__5 x_v =
    sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc))) (spt_enc'' (prod_enc num_enc bvi_exp_enc)) x_v -/
def sum_enc_list_enc_prod_enc_num__5 (x_v : List (Nat × Nat × bvi.exp) ⊕ spt (Nat × bvi.exp)) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc))) (spt_enc'' (prod_enc num_enc bvi_exp_enc)) x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__4 x_v =
    sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) x_v -/
def sum_enc_list_enc_prod_enc_num__4 (x_v : List (Nat × environment) ⊕ spt environment) : app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__3 x_v =
    sum_enc
      (list_enc
         (prod_enc num_enc
            (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
               (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))))
      (spt_enc''
         (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
            (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v -/
def sum_enc_list_enc_prod_enc_num__3 (x_v : List (Nat × spt environment) ⊕ spt (spt environment)) : app_list Nat :=
  sum_enc
    (list_enc
      (prod_enc num_enc
        (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
            (spt_enc'' source_to_flat_environment_enc) ∘
          fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)))
    (spt_enc''
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
    x_v

/- HOL4: ∀x_v.
    sum_enc_list_enc_prod_enc_num__2 x_v =
    sum_enc
      (list_enc
         (prod_enc num_enc
            (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
             (λv0. if wf v0 then INL (toAList v0) else INR v0))))
      (spt_enc''
         (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
          (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v -/
def sum_enc_list_enc_prod_enc_num__2 (x_v : List (Nat × spt Nat) ⊕ spt (spt Nat)) : app_list Nat :=
  sum_enc
    (list_enc
      (prod_enc num_enc
        (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
          if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)))
    (spt_enc''
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
        if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
    x_v

/- HOL4: ∀cv_v. cv_stack_to_lab_recordtype.config.seldef.reg_names cv_v = cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv$Num 0) -/
def cv_stack_to_lab_recordtype.config.seldef.reg_names (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst cv_v) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stack_to_lab_recordtype.config.seldef.perf_calls cv_v = cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv$Num 0) -/
def cv_stack_to_lab_recordtype.config.seldef.perf_calls (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_snd (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v. cv_stack_to_lab_recordtype.config.seldef.jump cv_v = cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv$Num 0) -/
def cv_stack_to_lab_recordtype.config.seldef.jump (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_fst (cv_snd cv_v)) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stack_to_lab_negate cv_v =
    cv_if (cv_lt (cv$Num 3) cv_v)
      (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 3) (cv$Num 2))
         (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 1) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 7) (cv$Num 6))
         (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 5) (cv$Num 4))) -/
def cv_stack_to_lab_negate (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) cv_v)
    (cv_if (cv_lt (cv.Num 5) cv_v) (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 3) (cv.Num 2))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 1) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 1) cv_v) (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 7) (cv.Num 6))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 5) (cv.Num 4)))

/- HOL4: ∀cv_v. cv_stack_to_lab_is_gen_gc cv_v = cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0) -/
def cv_stack_to_lab_is_gen_gc (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0)

/- HOL4: ∀cv_n cv_labs.
    cv_stack_to_lab_find_lab cv_n cv_labs =
    (let cv0 = cv_oEL cv_n cv_labs in cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Num 0)) -/
def cv_stack_to_lab_find_lab (cv_n : cv) (cv_labs : cv) : cv :=
  let cv0 := cv_oEL cv_n cv_labs;
  cv_if (cv_ispair cv0) (cv_snd cv0) (cv.Num 0)

/- HOL4: ∀cv_v.
    cv_stack_remove_stub_names cv_v =
    cv$Pair
      (cv$Pair (cv$Num 0)
         (cv$Pair (cv$Num 0)
            (cv$Pair (cv$Num 95)
               (cv$Pair (cv$Num 73) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Num 0))))))))
      (cv$Pair
         (cv$Pair (cv$Num 1)
            (cv$Pair (cv$Num 0)
               (cv$Pair (cv$Num 95)
                  (cv$Pair (cv$Num 72)
                     (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 48) (cv$Num 0)))))))))
         (cv$Pair
            (cv$Pair (cv$Num 2)
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 95)
                     (cv$Pair (cv$Num 72)
                        (cv$Pair (cv$Num 97)
                           (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 50) (cv$Num 0)))))))))
            (cv$Num 0))) -/
def cv_stack_remove_stub_names (cv_v : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 0)
      (cv.Pair (cv.Num 0)
        (cv.Pair (cv.Num 95)
          (cv.Pair (cv.Num 73) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Num 0))))))))
    (cv.Pair
      (cv.Pair (cv.Num 1)
        (cv.Pair (cv.Num 0)
          (cv.Pair (cv.Num 95)
            (cv.Pair (cv.Num 72)
              (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 48) (cv.Num 0)))))))))
      (cv.Pair
        (cv.Pair (cv.Num 2)
          (cv.Pair (cv.Num 0)
            (cv.Pair (cv.Num 95)
              (cv.Pair (cv.Num 72)
                (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 50) (cv.Num 0)))))))))
        (cv.Num 0)))

/- HOL4: ∀cv.
    cv_stack_remove_store_list cv =
    cv$Pair (cv$Num 0)
      (cv$Pair (cv$Num 1)
         (cv$Pair (cv$Num 3)
            (cv$Pair (cv$Num 7)
               (cv$Pair (cv$Num 2)
                  (cv$Pair (cv$Num 8)
                     (cv$Pair (cv$Num 11)
                        (cv$Pair (cv$Num 9)
                           (cv$Pair (cv$Num 10)
                              (cv$Pair (cv$Num 4)
                                 (cv$Pair (cv$Num 5)
                                    (cv$Pair (cv$Num 12)
                                       (cv$Pair (cv$Num 13)
                                          (cv$Pair (cv$Num 14)
                                             (cv$Pair (cv$Num 15)
                                                (cv$Pair (cv$Num 16)
                                                   (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 0))
                                                      (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 1))
                                                         (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 2))
                                                            (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 3))
                                                               (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 4))
                                                                  (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 5))
                                                                     (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 6))
                                                                        (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 7))
                                                                           (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 8))
                                                                              (cv$Pair (cv$Pair (cv$Num 17) (cv$Num 9))
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 17) (cv$Num 10))
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 17) (cv$Num 11))
                                                                                       (cv$Pair
                                                                                          (cv$Pair (cv$Num 17)
                                                                                             (cv$Num 12))
                                                                                          (cv$Pair
                                                                                             (cv$Pair (cv$Num 17)
                                                                                                (cv$Num 13))
                                                                                             (cv$Pair
                                                                                                (cv$Pair (cv$Num 17)
                                                                                                   (cv$Num 14))
                                                                                                (cv$Pair
                                                                                                   (cv$Pair (cv$Num 17)
                                                                                                      (cv$Num 15))
                                                                                                   (cv$Pair
                                                                                                      (cv$Pair
                                                                                                         (cv$Num 17)
                                                                                                         (cv$Num 16))
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair
                                                                                                            (cv$Num 17)
                                                                                                            (cv$Num 17))
                                                                                                         (cv$Pair
                                                                                                            (cv$Pair
                                                                                                               (cv$Num
                                                                                                                  17)
                                                                                                               (cv$Num
                                                                                                                  18))
                                                                                                            (cv$Pair
                                                                                                               (cv$Pair
                                                                                                                  (cv$Num
                                                                                                                     17)
                                                                                                                  (cv$Num
                                                                                                                     19))
                                                                                                               (cv$Pair
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Num
                                                                                                                        17)
                                                                                                                     (cv$Num
                                                                                                                        20))
                                                                                                                  (cv$Pair
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Num
                                                                                                                           17)
                                                                                                                        (cv$Num
                                                                                                                           21))
                                                                                                                     (cv$Pair
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Num
                                                                                                                              17)
                                                                                                                           (cv$Num
                                                                                                                              22))
                                                                                                                        (cv$Pair
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Num
                                                                                                                                 17)
                                                                                                                              (cv$Num
                                                                                                                                 23))
                                                                                                                           (cv$Pair
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Num
                                                                                                                                    17)
                                                                                                                                 (cv$Num
                                                                                                                                    24))
                                                                                                                              (cv$Pair
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Num
                                                                                                                                       17)
                                                                                                                                    (cv$Num
                                                                                                                                       25))
                                                                                                                                 (cv$Pair
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Num
                                                                                                                                          17)
                                                                                                                                       (cv$Num
                                                                                                                                          26))
                                                                                                                                    (cv$Pair
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Num
                                                                                                                                             17)
                                                                                                                                          (cv$Num
                                                                                                                                             27))
                                                                                                                                       (cv$Pair
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Num
                                                                                                                                                17)
                                                                                                                                             (cv$Num
                                                                                                                                                28))
                                                                                                                                          (cv$Pair
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Num
                                                                                                                                                   17)
                                                                                                                                                (cv$Num
                                                                                                                                                   29))
                                                                                                                                             (cv$Pair
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Num
                                                                                                                                                      17)
                                                                                                                                                   (cv$Num
                                                                                                                                                      30))
                                                                                                                                                (cv$Pair
                                                                                                                                                   (cv$Pair
                                                                                                                                                      (cv$Num
                                                                                                                                                         17)
                                                                                                                                                      (cv$Num
                                                                                                                                                         31))
                                                                                                                                                   (cv$Num
                                                                                                                                                      0)))))))))))))))))))))))))))))))))))))))))))))))) -/
def cv_stack_remove_store_list (cv : HOL.cv) : HOL.cv :=
  HOL.cv.Pair (HOL.cv.Num 0)
    (HOL.cv.Pair (HOL.cv.Num 1)
      (HOL.cv.Pair (HOL.cv.Num 3)
        (HOL.cv.Pair (HOL.cv.Num 7)
          (HOL.cv.Pair (HOL.cv.Num 2)
            (HOL.cv.Pair (HOL.cv.Num 8)
              (HOL.cv.Pair (HOL.cv.Num 11)
                (HOL.cv.Pair (HOL.cv.Num 9)
                  (HOL.cv.Pair (HOL.cv.Num 10)
                    (HOL.cv.Pair (HOL.cv.Num 4)
                      (HOL.cv.Pair (HOL.cv.Num 5)
                        (HOL.cv.Pair (HOL.cv.Num 12)
                          (HOL.cv.Pair (HOL.cv.Num 13)
                            (HOL.cv.Pair (HOL.cv.Num 14)
                              (HOL.cv.Pair (HOL.cv.Num 15)
                                (HOL.cv.Pair (HOL.cv.Num 16)
                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 0))
                                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 1))
                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 2))
                                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 3))
                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 4))
                                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 5))
                                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 6))
                                                (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 7))
                                                  (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 8))
                                                    (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 9))
                                                      (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 10))
                                                        (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 11))
                                                          (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 12))
                                                            (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 13))
                                                              (HOL.cv.Pair (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 14))
                                                                (HOL.cv.Pair
                                                                  (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 15))
                                                                  (HOL.cv.Pair
                                                                    (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 16))
                                                                    (HOL.cv.Pair
                                                                      (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 17))
                                                                      (HOL.cv.Pair
                                                                        (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 18))
                                                                        (HOL.cv.Pair
                                                                          (HOL.cv.Pair (HOL.cv.Num 17) (HOL.cv.Num 19))
                                                                          (HOL.cv.Pair
                                                                            (HOL.cv.Pair (HOL.cv.Num 17)
                                                                              (HOL.cv.Num 20))
                                                                            (HOL.cv.Pair
                                                                              (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                (HOL.cv.Num 21))
                                                                              (HOL.cv.Pair
                                                                                (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                  (HOL.cv.Num 22))
                                                                                (HOL.cv.Pair
                                                                                  (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                    (HOL.cv.Num 23))
                                                                                  (HOL.cv.Pair
                                                                                    (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                      (HOL.cv.Num 24))
                                                                                    (HOL.cv.Pair
                                                                                      (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                        (HOL.cv.Num 25))
                                                                                      (HOL.cv.Pair
                                                                                        (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                          (HOL.cv.Num 26))
                                                                                        (HOL.cv.Pair
                                                                                          (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                            (HOL.cv.Num 27))
                                                                                          (HOL.cv.Pair
                                                                                            (HOL.cv.Pair (HOL.cv.Num 17)
                                                                                              (HOL.cv.Num 28))
                                                                                            (HOL.cv.Pair
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Num 17)
                                                                                                (HOL.cv.Num 29))
                                                                                              (HOL.cv.Pair
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Num 17)
                                                                                                  (HOL.cv.Num 30))
                                                                                                (HOL.cv.Pair
                                                                                                  (HOL.cv.Pair
                                                                                                    (HOL.cv.Num 17)
                                                                                                    (HOL.cv.Num 31))
                                                                                                  (HOL.cv.Num
                                                                                                    0))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: ∀cv_name.
    cv_stack_remove_store_pos cv_name =
    (let
       cv0 = cv_INDEX_FIND_0_lam___store_list (cv_stack_remove_store_list (cv$Num 0)) cv_name (cv$Num 0)
     in
       cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_add (cv_fst (cv_snd cv0)) (cv$Num 1)) (cv$Num 0))
         (cv$Num 0)) -/
def cv_stack_remove_store_pos (cv_name : cv) : cv :=
  let cv0 := cv_INDEX_FIND_0_lam___store_list (cv_stack_remove_store_list (cv.Num 0)) cv_name (cv.Num 0);
  cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_add (cv_fst (cv_snd cv0)) (cv.Num 1)) (cv.Num 0)) (cv.Num 0)

/- HOL4: ∀cv. cv_stack_remove_store_length cv = cv$Num 48 -/
def cv_stack_remove_store_length (cv : HOL.cv) : HOL.cv := HOL.cv.Num 48

/- HOL4: ∀cv_f cv_v.
    cv_stack_names_dest_find_name cv_f cv_v =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_misc_tlookup cv_f (cv_snd cv_v)))
      (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv_snd cv_v)) (cv$Num 0)) -/
def cv_stack_names_dest_find_name (cv_f : cv) (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_misc_tlookup cv_f (cv_snd cv_v)))
    (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv_snd cv_v)) (cv.Num 0))

/- HOL4: ∀x_v. spt_enc'_unit_enc x_v = spt_enc' unit_enc x_v -/
def spt_enc'_unit_enc (x_v : spt Unit) : app_list Nat := spt_enc' unit_enc x_v

/- HOL4: ∀x_v. spt_enc'_source_to_flat_enviro x_v = spt_enc' source_to_flat_environment_enc x_v -/
def spt_enc'_source_to_flat_enviro (x_v : spt environment) : app_list Nat :=
  spt_enc' source_to_flat_environment_enc x_v

/- HOL4: ∀x_v. spt_enc'_prod_enc_num_enc_bvl_ x_v = spt_enc' (prod_enc num_enc bvl_exp_enc) x_v -/
def spt_enc'_prod_enc_num_enc_bvl_ (x_v : spt (Nat × bvl.exp)) : app_list Nat :=
  spt_enc' (prod_enc num_enc bvl_exp_enc) x_v

/- HOL4: ∀x_v. spt_enc'_prod_enc_num_enc_bvi_ x_v = spt_enc' (prod_enc num_enc bvi_exp_enc) x_v -/
def spt_enc'_prod_enc_num_enc_bvi_ (x_v : spt (Nat × bvi.exp)) : app_list Nat :=
  spt_enc' (prod_enc num_enc bvi_exp_enc) x_v

/- HOL4: ∀x_v.
    spt_enc'_o_sum_enc_list_enc_pr x_v =
    spt_enc'
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
       (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v -/
def spt_enc'_o_sum_enc_list_enc_pr (x_v : spt (spt Nat)) : app_list Nat :=
  spt_enc'
    (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
      if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
    x_v

/- HOL4: ∀x_v.
    spt_enc'_o_sum_enc_list_enc_pr_1 x_v =
    spt_enc'
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
       (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v -/
def spt_enc'_o_sum_enc_list_enc_pr_1 (x_v : spt (spt environment)) : app_list Nat :=
  spt_enc'
    (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
      fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
    x_v

/- HOL4: ∀x_v. spt_enc'_num_enc x_v = spt_enc' num_enc x_v -/
def spt_enc'_num_enc (x_v : spt Nat) : app_list Nat := spt_enc' num_enc x_v

/- HOL4: ∀x_v. spt_enc'_clos_known_val_approx x_v = spt_enc' clos_known_val_approx_enc x_v -/
def spt_enc'_clos_known_val_approx (x_v : spt val_approx) : app_list Nat :=
  spt_enc' clos_known_val_approx_enc x_v

/- HOL4: ∀x_t. spt_enc''_unit_enc x_t = spt_enc'' unit_enc x_t -/
def spt_enc''_unit_enc (x_t : spt Unit) : app_list Nat := spt_enc'' unit_enc x_t

/- HOL4: ∀x_t. spt_enc''_source_to_flat_envir x_t = spt_enc'' source_to_flat_environment_enc x_t -/
def spt_enc''_source_to_flat_envir (x_t : spt environment) : app_list Nat :=
  spt_enc'' source_to_flat_environment_enc x_t

/- HOL4: ∀x_t. spt_enc''_prod_enc_num_enc_bvl x_t = spt_enc'' (prod_enc num_enc bvl_exp_enc) x_t -/
def spt_enc''_prod_enc_num_enc_bvl (x_t : spt (Nat × bvl.exp)) : app_list Nat :=
  spt_enc'' (prod_enc num_enc bvl_exp_enc) x_t

/- HOL4: ∀x_t. spt_enc''_prod_enc_num_enc_bvi x_t = spt_enc'' (prod_enc num_enc bvi_exp_enc) x_t -/
def spt_enc''_prod_enc_num_enc_bvi (x_t : spt (Nat × bvi.exp)) : app_list Nat :=
  spt_enc'' (prod_enc num_enc bvi_exp_enc) x_t

/- HOL4: ∀x_t.
    spt_enc''_o_sum_enc_list_enc_p x_t =
    spt_enc''
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
       (λv1. if wf v1 then INL (toAList v1) else INR v1)) x_t -/
def spt_enc''_o_sum_enc_list_enc_p (x_t : spt (spt Nat)) : app_list Nat :=
  spt_enc''
    (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v1 =>
      if wf v1 then Sum.inl (toAList v1) else Sum.inr v1)
    x_t

/- HOL4: ∀x_t.
    spt_enc''_o_sum_enc_list_enc_p_2 x_t =
    spt_enc''
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
       (λv1. if wf v1 then INL (toAList v1) else INR v1)) x_t -/
def spt_enc''_o_sum_enc_list_enc_p_2 (x_t : spt (spt environment)) : app_list Nat :=
  spt_enc''
    (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
      fun v1 => if wf v1 then Sum.inl (toAList v1) else Sum.inr v1)
    x_t

/- HOL4: ∀x_t. spt_enc''_num_enc x_t = spt_enc'' num_enc x_t -/
def spt_enc''_num_enc (x_t : spt Nat) : app_list Nat := spt_enc'' num_enc x_t

/- HOL4: ∀x_t. spt_enc''_clos_known_val_appro x_t = spt_enc'' clos_known_val_approx_enc x_t -/
def spt_enc''_clos_known_val_appro (x_t : spt val_approx) : app_list Nat :=
  spt_enc'' clos_known_val_approx_enc x_t

/- HOL4: ∀x_acc x_i x_v y_v1 y_v1'' y_v0 y_v1' y_v0'.
    split_at_pki_lam_lam___SND_lam x_acc x_i x_v y_v1 y_v1'' y_v0 y_v1' y_v0' =
    split_at_pki (λv8 v9. SND v9 = y_v0')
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
         | v10::v11 => (v8 ++ v11,v10::(y_v0',y_v1'')::y_v1',y_v1)) x_v x_i x_acc -/
def split_at_pki_lam_lam___SND_lam {α : Type} (x_acc : List (Option α × Option α)) (x_i : Nat) (x_v : List (Option α × Option α)) (y_v1 : List (Option α × Option α)) (y_v1'' : Option α) (y_v0 : List (Option α × Option α)) (y_v1' : List (Option α × Option α)) (y_v0' : Option α) : List (Option α × Option α) × List (Option α × Option α) × List (Option α × Option α) :=
  split_at_pki (fun v8 v9 => Prod.snd v9 = y_v0')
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
    x_v x_i x_acc

/- HOL4: ∀x_z x_y x_x x_neg.
    sort3_tail_lam_lam_pair_CASE_l x_z x_y x_x x_neg =
    sort3_tail x_neg
      (λv6 v7.
         case v6 of
           (v8,v10,v11) =>
             case v7 of (v12,v14,v15) => if v10 = v14 then if v11 = v15 then v8 < v12 else v11 < v15 else v10 < v14) x_x
      x_y x_z -/
def sort3_tail_lam_lam_pair_CASE_l (x_z : Nat × Nat × Nat) (x_y : Nat × Nat × Nat) (x_x : Nat × Nat × Nat) (x_neg : Prop) : List (Nat × Nat × Nat) :=
  sort3_tail x_neg
    (fun v6 v7 =>
      match v6 with
      | (v8, v9) =>
        match v9 with
        | (v10, v11) =>
          match v7 with
          | (v12, v13) =>
            match v13 with
            | (v14, v15) => if v10 = v14 then if v11 = v15 then v8 < v12 else v11 < v15 else v10 < v14)
    x_x x_y x_z

/- HOL4: ∀x_y x_x x_neg.
    sort2_tail_lam_lam_pair_CASE_l x_y x_x x_neg =
    sort2_tail x_neg
      (λv4 v5.
         case v4 of
           (v6,v8,v9) =>
             case v5 of (v10,v12,v13) => if v8 = v12 then if v9 = v13 then v6 < v10 else v9 < v13 else v8 < v12) x_x x_y -/
def sort2_tail_lam_lam_pair_CASE_l (x_y : Nat × Nat × Nat) (x_x : Nat × Nat × Nat) (x_neg : Prop) : List (Nat × Nat × Nat) :=
  sort2_tail x_neg
    (fun v4 v5 =>
      match v4 with
      | (v6, v7) =>
        match v7 with
        | (v8, v9) =>
          match v5 with
          | (v10, v11) =>
            match v11 with
            | (v12, v13) => if v8 = v12 then if v9 = v13 then v6 < v10 else v9 < v13 else v8 < v12)
    x_x x_y

/- HOL4: ∀cv_cenv cv_n_opt cv_l.
    cv_semanticPrimitives_do_con_check cv_cenv cv_n_opt cv_l =
    cv_if (cv_ispair cv_n_opt)
      (let
         cv0 = cv_namespace_nsLookup cv_cenv (cv_snd cv_n_opt)
       in
         cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_eq cv_l (cv_fst (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))
      (cv$Num 1) -/
def cv_semanticPrimitives_do_con_check (cv_cenv : cv) (cv_n_opt : cv) (cv_l : cv) : cv :=
  cv_if (cv_ispair cv_n_opt)
    (let cv0 := cv_namespace_nsLookup cv_cenv (cv_snd cv_n_opt);
    cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv_eq cv_l (cv_fst (cv_snd cv0))) (cv.Num 0)) (cv.Num 0))
    (cv.Num 1)

/- HOL4: ∀cv_stamp cv_condefs.
    cv_semanticPrimitives_build_constrs cv_stamp cv_condefs =
    cv_list_mapi_0_lam_lam_pair_CASE_' cv_condefs cv_stamp (cv$Num 0) -/
def cv_semanticPrimitives_build_constrs (cv_stamp : cv) (cv_condefs : cv) : cv :=
  cv_list_mapi_0_lam_lam_pair_CASE_' cv_condefs cv_stamp (cv.Num 0)

/- HOL4: ∀cv_v cv_next_stamp.
    cv_semanticPrimitives_build_tdefs cv_next_stamp cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_namespace_nsAppend (cv_semanticPrimitives_build_tdefs (cv_add cv_next_stamp (cv$Num 1)) (cv_snd cv_v))
               (cv_namespace_alist_to_ns
                  (cv_REVERSE (cv_semanticPrimitives_build_constrs cv_next_stamp (cv_snd (cv_snd (cv_fst cv_v)))))))
            (cv$Num 0)) (cv$Num 0)) (cv_namespace_alist_to_ns (cv$Num 0)) -/
def cv_semanticPrimitives_build_tdefs (cv_next_stamp : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_ispair (cv_fst cv_v))
      (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_namespace_nsAppend (cv_semanticPrimitives_build_tdefs (cv_add cv_next_stamp (cv.Num 1)) (cv_snd cv_v))
          (cv_namespace_alist_to_ns
            (cv_REVERSE (cv_semanticPrimitives_build_constrs cv_next_stamp (cv_snd (cv_snd (cv_fst cv_v)))))))
        (cv.Num 0))
      (cv.Num 0))
    (cv_namespace_alist_to_ns (cv.Num 0))

/- HOL4: ∀cv_v cv_t.
    cv_reg_alloc_numset_list_delete cv_v cv_t =
    cv_if (cv_ispair cv_v) (cv_reg_alloc_numset_list_delete (cv_snd cv_v) (cv_delete (cv_fst cv_v) cv_t)) cv_t -/
def cv_reg_alloc_numset_list_delete (cv_v : cv) (cv_t : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_reg_alloc_numset_list_delete (cv_snd cv_v) (cv_delete (cv_fst cv_v) cv_t)) cv_t

/- HOL4: ∀x_v.
    prod_enc_o_sum_enc_list_enc_pr x_v =
    prod_enc
      (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) ∘
       (λv0. if wf v0 then INL (toAList v0) else INR v0))
      (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc))) x_v -/
def prod_enc_o_sum_enc_list_enc_pr (x_v : spt Unit × List (Nat × Nat × closLang.exp)) : app_list Nat :=
  prod_enc
    (sum_enc (list_enc (prod_enc num_enc unit_enc)) (spt_enc'' unit_enc) ∘ fun v0 =>
      if wf v0 then Sum.inl (toAList v0) else Sum.inr v0)
    (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc))) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_unit_enc x_v = prod_enc num_enc unit_enc x_v -/
def prod_enc_num_enc_unit_enc (x_v : Nat × Unit) : app_list Nat := prod_enc num_enc unit_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_unit x_v = prod_enc num_enc (spt_enc' unit_enc) x_v -/
def prod_enc_num_enc_spt_enc'_unit (x_v : Nat × spt Unit) : app_list Nat :=
  prod_enc num_enc (spt_enc' unit_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_sour x_v = prod_enc num_enc (spt_enc' source_to_flat_environment_enc) x_v -/
def prod_enc_num_enc_spt_enc'_sour (x_v : Nat × spt environment) : app_list Nat :=
  prod_enc num_enc (spt_enc' source_to_flat_environment_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_prod x_v = prod_enc num_enc (spt_enc' (prod_enc num_enc bvi_exp_enc)) x_v -/
def prod_enc_num_enc_spt_enc'_prod (x_v : Nat × spt (Nat × bvi.exp)) : app_list Nat :=
  prod_enc num_enc (spt_enc' (prod_enc num_enc bvi_exp_enc)) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_prod_2 x_v = prod_enc num_enc (spt_enc' (prod_enc num_enc bvl_exp_enc)) x_v -/
def prod_enc_num_enc_spt_enc'_prod_2 (x_v : Nat × spt (Nat × bvl.exp)) : app_list Nat :=
  prod_enc num_enc (spt_enc' (prod_enc num_enc bvl_exp_enc)) x_v

/- HOL4: ∀x_v.
    prod_enc_num_enc_spt_enc'_o_su x_v =
    prod_enc num_enc
      (spt_enc'
         (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
          (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v -/
def prod_enc_num_enc_spt_enc'_o_su (x_v : Nat × spt (spt Nat)) : app_list Nat :=
  prod_enc num_enc
    (spt_enc'
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v0 =>
        if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
    x_v

/- HOL4: ∀x_v.
    prod_enc_num_enc_spt_enc'_o_su_2 x_v =
    prod_enc num_enc
      (spt_enc'
         (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
            (spt_enc'' source_to_flat_environment_enc) ∘ (λv0. if wf v0 then INL (toAList v0) else INR v0))) x_v -/
def prod_enc_num_enc_spt_enc'_o_su_2 (x_v : Nat × spt (spt environment)) : app_list Nat :=
  prod_enc num_enc
    (spt_enc'
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        fun v0 => if wf v0 then Sum.inl (toAList v0) else Sum.inr v0))
    x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_num_ x_v = prod_enc num_enc (spt_enc' num_enc) x_v -/
def prod_enc_num_enc_spt_enc'_num_ (x_v : Nat × spt Nat) : app_list Nat :=
  prod_enc num_enc (spt_enc' num_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_spt_enc'_clos x_v = prod_enc num_enc (spt_enc' clos_known_val_approx_enc) x_v -/
def prod_enc_num_enc_spt_enc'_clos (x_v : Nat × spt val_approx) : app_list Nat :=
  prod_enc num_enc (spt_enc' clos_known_val_approx_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_source_to_fla x_v = prod_enc num_enc source_to_flat_environment_enc x_v -/
def prod_enc_num_enc_source_to_fla (x_v : Nat × environment) : app_list Nat :=
  prod_enc num_enc source_to_flat_environment_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_prod_enc_num_ x_v = prod_enc num_enc (prod_enc num_enc bvi_exp_enc) x_v -/
def prod_enc_num_enc_prod_enc_num_ (x_v : Nat × Nat × bvi.exp) : app_list Nat :=
  prod_enc num_enc (prod_enc num_enc bvi_exp_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_prod_enc_num__3 x_v = prod_enc num_enc (prod_enc num_enc closLang_exp_enc) x_v -/
def prod_enc_num_enc_prod_enc_num__3 (x_v : Nat × Nat × closLang.exp) : app_list Nat :=
  prod_enc num_enc (prod_enc num_enc closLang_exp_enc) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_prod_enc_num__2 x_v = prod_enc num_enc (prod_enc num_enc bvl_exp_enc) x_v -/
def prod_enc_num_enc_prod_enc_num__2 (x_v : Nat × Nat × bvl.exp) : app_list Nat :=
  prod_enc num_enc (prod_enc num_enc bvl_exp_enc) x_v

/- HOL4: ∀x_v.
    prod_enc_num_enc_option_enc_pr x_v =
    prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))) x_v -/
def prod_enc_num_enc_option_enc_pr (x_v : Nat × Option (Nat × List (Nat × Nat))) : app_list Nat :=
  prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))) x_v

/- HOL4: ∀x_v.
    prod_enc_num_enc_o_sum_enc_lis x_v =
    prod_enc num_enc
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
       (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v -/
def prod_enc_num_enc_o_sum_enc_lis (x_v : Nat × spt Nat) : app_list Nat :=
  prod_enc num_enc
    (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
      if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
    x_v

/- HOL4: ∀x_v.
    prod_enc_num_enc_o_sum_enc_lis_2 x_v =
    prod_enc num_enc
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
       (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v -/
def prod_enc_num_enc_o_sum_enc_lis_2 (x_v : Nat × spt environment) : app_list Nat :=
  prod_enc num_enc
    (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
      fun v2 => if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
    x_v

/- HOL4: ∀x_v. prod_enc_num_enc_num_enc x_v = prod_enc num_enc num_enc x_v -/
def prod_enc_num_enc_num_enc (x_v : Nat × Nat) : app_list Nat := prod_enc num_enc num_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_list_enc_prod x_v = prod_enc num_enc (list_enc (prod_enc num_enc num_enc)) x_v -/
def prod_enc_num_enc_list_enc_prod (x_v : Nat × List (Nat × Nat)) : app_list Nat :=
  prod_enc num_enc (list_enc (prod_enc num_enc num_enc)) x_v

/- HOL4: ∀x_v. prod_enc_num_enc_closLang_exp_ x_v = prod_enc num_enc closLang_exp_enc x_v -/
def prod_enc_num_enc_closLang_exp_ (x_v : Nat × closLang.exp) : app_list Nat :=
  prod_enc num_enc closLang_exp_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_clos_known_va x_v = prod_enc num_enc clos_known_val_approx_enc x_v -/
def prod_enc_num_enc_clos_known_va (x_v : Nat × val_approx) : app_list Nat :=
  prod_enc num_enc clos_known_val_approx_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_bvl_exp_enc x_v = prod_enc num_enc bvl_exp_enc x_v -/
def prod_enc_num_enc_bvl_exp_enc (x_v : Nat × bvl.exp) : app_list Nat := prod_enc num_enc bvl_exp_enc x_v

/- HOL4: ∀x_v. prod_enc_num_enc_bvi_exp_enc x_v = prod_enc num_enc bvi_exp_enc x_v -/
def prod_enc_num_enc_bvi_exp_enc (x_v : Nat × bvi.exp) : app_list Nat := prod_enc num_enc bvi_exp_enc x_v

/- HOL4: ∀x_v. prod_enc_mlstring_enc_source_t x_v = prod_enc mlstring_enc source_to_flat_var_name_enc x_v -/
def prod_enc_mlstring_enc_source_t (x_v : mlstring × var_name) : app_list Nat :=
  prod_enc mlstring_enc source_to_flat_var_name_enc x_v

/- HOL4: ∀x_v. prod_enc_mlstring_enc_prod_enc x_v = prod_enc mlstring_enc (prod_enc num_enc num_enc) x_v -/
def prod_enc_mlstring_enc_prod_enc (x_v : mlstring × Nat × Nat) : app_list Nat :=
  prod_enc mlstring_enc (prod_enc num_enc num_enc) x_v

/- HOL4: ∀x_v.
    prod_enc_mlstring_enc_prod_enc_2 x_v =
    prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) x_v -/
def prod_enc_mlstring_enc_prod_enc_2 (x_v : mlstring × Nat × Option (Nat × List (Nat × Nat))) : app_list Nat :=
  prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))) x_v

/- HOL4: ∀cv_st.
    cv_parmove_fstep cv_st =
    cv_if (cv_ispair cv_st)
      (cv_if (cv_ispair (cv_snd cv_st))
         (cv_if (cv_ispair (cv_fst (cv_snd cv_st)))
            (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv_st))))
               (cv_split_at_pki_lam_lam___SND_lam (cv$Num 0) (cv$Num 0) (cv_fst cv_st) (cv_snd (cv_snd cv_st))
                  (cv_snd (cv_fst (cv_fst (cv_snd cv_st)))) (cv_fst cv_st) (cv_snd (cv_fst (cv_snd cv_st)))
                  (cv_fst (cv_fst (cv_fst (cv_snd cv_st))))) (cv$Num 0))
            (cv_if (cv_ispair (cv_fst cv_st))
               (cv_if (cv_ispair (cv_fst (cv_fst cv_st)))
                  (cv_if (cv_eq (cv_snd (cv_fst (cv_fst cv_st))) (cv_fst (cv_fst (cv_fst cv_st))))
                     (cv$Pair (cv_snd (cv_fst cv_st)) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_st))))
                     (cv$Pair (cv_snd (cv_fst cv_st))
                        (cv$Pair
                           (cv$Pair (cv$Pair (cv_fst (cv_fst (cv_fst cv_st))) (cv_snd (cv_fst (cv_fst cv_st))))
                              (cv$Num 0)) (cv_snd (cv_snd cv_st))))) (cv$Num 0)) cv_st)) (cv$Num 0)) (cv$Num 0) -/
def cv_parmove_fstep (cv_st : cv) : cv :=
  cv_if (cv_ispair cv_st)
    (cv_if (cv_ispair (cv_snd cv_st))
      (cv_if (cv_ispair (cv_fst (cv_snd cv_st)))
        (cv_if (cv_ispair (cv_fst (cv_fst (cv_snd cv_st))))
          (cv_split_at_pki_lam_lam___SND_lam (cv.Num 0) (cv.Num 0) (cv_fst cv_st) (cv_snd (cv_snd cv_st))
            (cv_snd (cv_fst (cv_fst (cv_snd cv_st)))) (cv_fst cv_st) (cv_snd (cv_fst (cv_snd cv_st)))
            (cv_fst (cv_fst (cv_fst (cv_snd cv_st)))))
          (cv.Num 0))
        (cv_if (cv_ispair (cv_fst cv_st))
          (cv_if (cv_ispair (cv_fst (cv_fst cv_st)))
            (cv_if (cv_eq (cv_snd (cv_fst (cv_fst cv_st))) (cv_fst (cv_fst (cv_fst cv_st))))
              (cv.Pair (cv_snd (cv_fst cv_st)) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_st))))
              (cv.Pair (cv_snd (cv_fst cv_st))
                (cv.Pair
                  (cv.Pair (cv.Pair (cv_fst (cv_fst (cv_fst cv_st))) (cv_snd (cv_fst (cv_fst cv_st)))) (cv.Num 0))
                  (cv_snd (cv_snd cv_st)))))
            (cv.Num 0))
          cv_st))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀cv_s.
    cv_parmove_pmov cv_s =
    cv_if (cv_ispair cv_s)
      (cv_if (cv_ispair (cv_fst cv_s)) (cv_parmove_pmov (cv_parmove_fstep cv_s))
         (cv_if (cv_ispair (cv_snd cv_s))
            (cv_if (cv_ispair (cv_fst (cv_snd cv_s))) (cv_parmove_pmov (cv_parmove_fstep cv_s)) cv_s) (cv$Num 0)))
      (cv$Num 0) -/
/-- the loop of `cv_parmove_pmov`: the next arguments, or the result -/
def run_cv_parmove_pmov : cv → cv ⊕ cv
  | cv_s =>
    if c2b (cv_ispair cv_s) then
      if c2b (cv_ispair (cv_fst cv_s)) then
        .inl (cv_parmove_fstep cv_s)
      else
        if c2b (cv_ispair (cv_snd cv_s)) then
          if c2b (cv_ispair (cv_fst (cv_snd cv_s))) then
            .inl (cv_parmove_fstep cv_s)
          else
            .inr (cv_s)
        else
          .inr (cv.Num 0)
    else
      .inr (cv.Num 0)
def cv_parmove_pmov (cv_s : cv) : cv := TAILREC run_cv_parmove_pmov cv_s

/- HOL4: ∀cv_xs.
    cv_parmove_parmove cv_xs =
    cv_REVERSE
      (cv_snd
         (cv_snd (cv_parmove_pmov (cv$Pair (cv_MAP_lam_pair_CASE_lam_lam___SO cv_xs) (cv$Pair (cv$Num 0) (cv$Num 0)))))) -/
def cv_parmove_parmove (cv_xs : cv) : cv :=
  cv_REVERSE
    (cv_snd
      (cv_snd (cv_parmove_pmov (cv.Pair (cv_MAP_lam_pair_CASE_lam_lam___SO cv_xs) (cv.Pair (cv.Num 0) (cv.Num 0))))))

/- HOL4: ∀x_v. option_enc_prod_enc_num_enc_li x_v = option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))) x_v -/
def option_enc_prod_enc_num_enc_li (x_v : Option (Nat × List (Nat × Nat))) : app_list Nat :=
  option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))) x_v

/- HOL4: ∀x_v.
    option_enc_o_sum_enc_list_enc_ x_v =
    option_enc
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
       (λv2. if wf v2 then INL (toAList v2) else INR v2)) x_v -/
def option_enc_o_sum_enc_list_enc_ (x_v : Option (spt Nat)) : app_list Nat :=
  option_enc
    (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v2 =>
      if wf v2 then Sum.inl (toAList v2) else Sum.inr v2)
    x_v

/- HOL4: ∀x_v. option_enc_list_enc_ffi_ffinam x_v = option_enc (list_enc ffi_ffiname_enc) x_v -/
def option_enc_list_enc_ffi_ffinam (x_v : Option (List ffiname)) : app_list Nat :=
  option_enc (list_enc ffi_ffiname_enc) x_v

/- HOL4: ∀x_v. option_enc_clos_known_config_e x_v = option_enc clos_known_config_enc x_v -/
def option_enc_clos_known_config_e (x_v : Option config) : app_list Nat :=
  option_enc clos_known_config_enc x_v

/- HOL4: ∀x_v. option_enc'_num_enc' x_v = option_enc' num_enc' x_v -/
def option_enc'_num_enc' (x_v : Option Nat) : num_tree := option_enc' num_enc' x_v

/- HOL4: ∀x_v. option_enc'_list_enc'_num_enc' x_v = option_enc' (list_enc' num_enc') x_v -/
def option_enc'_list_enc'_num_enc' (x_v : Option (List Nat)) : num_tree :=
  option_enc' (list_enc' num_enc') x_v

/- HOL4: ∀cv_n.
    cv_num_list_enc_dec_num_to_chars cv_n =
    cv_if (cv_lt (cv$Num 0) cv_n)
      (cv_if (cv_sub (cv$Num 1) (cv_lt cv_n (cv$Num 30)))
         (cv$Pair (cv_add (cv_add (cv_mod cv_n (cv$Num 30)) (cv$Num 32)) (cv$Num 30))
            (cv_num_list_enc_dec_num_to_chars (cv_div cv_n (cv$Num 30)))) (cv$Pair (cv_add cv_n (cv$Num 32)) (cv$Num 0)))
      (cv$Pair (cv$Num 32) (cv$Num 0)) -/
def cv_num_list_enc_dec_num_to_chars (cv_n : cv) : cv :=
  cv_if (cv_lt (cv.Num 0) cv_n)
    (cv_if (cv_sub (cv.Num 1) (cv_lt cv_n (cv.Num 30)))
      (cv.Pair (cv_add (cv_add (cv_mod cv_n (cv.Num 30)) (cv.Num 32)) (cv.Num 30))
        (cv_num_list_enc_dec_num_to_chars (cv_div cv_n (cv.Num 30))))
      (cv.Pair (cv_add cv_n (cv.Num 32)) (cv.Num 0)))
    (cv.Pair (cv.Num 32) (cv.Num 0))

/- HOL4: ∀cv_v cv_res.
    cv_num_list_enc_dec_rev_nums_to_chars cv_v cv_res =
    cv_if (cv_ispair cv_v)
      (cv_num_list_enc_dec_rev_nums_to_chars (cv_snd cv_v)
         (cv_APPEND (cv_num_list_enc_dec_num_to_chars (cv_fst cv_v)) cv_res)) cv_res -/
def cv_num_list_enc_dec_rev_nums_to_chars (cv_v : cv) (cv_res : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_num_list_enc_dec_rev_nums_to_chars (cv_snd cv_v)
      (cv_APPEND (cv_num_list_enc_dec_num_to_chars (cv_fst cv_v)) cv_res))
    cv_res

/- HOL4: ∀cv_arg. cv_num_list_enc_dec_bool_enc cv_arg = cv_num_list_enc_dec_num_enc (cv_if cv_arg (cv$Num 1) (cv$Num 0)) -/
def cv_num_list_enc_dec_bool_enc (cv_arg : cv) : cv :=
  cv_num_list_enc_dec_num_enc (cv_if cv_arg (cv.Num 1) (cv.Num 0))

/- HOL4: ∀cv_v cv_res.
    cv_num_list_enc_dec_append_rev cv_v cv_res =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
         (cv_num_list_enc_dec_append_rev (cv_snd (cv_snd cv_v))
            (cv_num_list_enc_dec_append_rev (cv_fst (cv_snd cv_v)) cv_res)) (cv_REV (cv_snd cv_v) cv_res)) cv_res -/
def cv_num_list_enc_dec_append_rev (cv_v : cv) (cv_res : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_num_list_enc_dec_append_rev (cv_snd (cv_snd cv_v))
        (cv_num_list_enc_dec_append_rev (cv_fst (cv_snd cv_v)) cv_res))
      (cv_REV (cv_snd cv_v) cv_res))
    cv_res

/- HOL4: (∀ys xs.
     namespace_enc'_2 (Bind xs ys) =
     Append
       (list_enc
          (prod_enc mlstring_enc
             (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc)))))) xs)
       (namespace_enc'_2_list ys)) ∧ namespace_enc'_2_list [] = List [0] ∧
  ∀xs x m.
    namespace_enc'_2_list ((m,x)::xs) =
    Append (Append (List [1]) (mlstring_enc m)) (Append (namespace_enc'_2 x) (namespace_enc'_2_list xs)) -/
mutual
def namespace_enc'_2 : «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat))) → app_list Nat
  | «namespace».Bind xs ys =>
    app_list.Append
      (list_enc
        (prod_enc mlstring_enc (prod_enc num_enc (option_enc (prod_enc num_enc (list_enc (prod_enc num_enc num_enc))))))
        xs)
      (namespace_enc'_2_list ys)
def namespace_enc'_2_list : List (mlstring × «namespace».namespace mlstring mlstring (Nat × Option (Nat × List (Nat × Nat)))) → app_list Nat
  | [] => app_list.List [0]
  | (m, x) :: xs =>
    app_list.Append (app_list.Append (app_list.List [1]) (mlstring_enc m))
      (app_list.Append (namespace_enc'_2 x) (namespace_enc'_2_list xs))
end

/- HOL4: (∀ys xs.
     namespace_enc'_1 (Bind xs ys) =
     Append (list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) xs) (namespace_enc'_1_list ys)) ∧
  namespace_enc'_1_list [] = List [0] ∧
  ∀xs x m.
    namespace_enc'_1_list ((m,x)::xs) =
    Append (Append (List [1]) (mlstring_enc m)) (Append (namespace_enc'_1 x) (namespace_enc'_1_list xs)) -/
mutual
def namespace_enc'_1 : «namespace».namespace mlstring mlstring var_name → app_list Nat
  | «namespace».Bind xs ys =>
    app_list.Append (list_enc (prod_enc mlstring_enc source_to_flat_var_name_enc) xs) (namespace_enc'_1_list ys)
def namespace_enc'_1_list : List (mlstring × «namespace».namespace mlstring mlstring var_name) → app_list Nat
  | [] => app_list.List [0]
  | (m, x) :: xs =>
    app_list.Append (app_list.Append (app_list.List [1]) (mlstring_enc m))
      (app_list.Append (namespace_enc'_1 x) (namespace_enc'_1_list xs))
end

/- HOL4: (∀cv_v cv_p.
     cv_collect_conses cv_p cv_v =
     cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
       (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v)) (cv_collect_conses cv_p (cv_fst (cv_snd cv_v)))
                (cv$Pair
                   (cv$Pair (cv$Num 1)
                      (cv$Pair (cv_fst (cv_snd cv_v)) (cv_collect_conses (cv$Num 0) (cv_snd (cv_snd cv_v))))) cv_p))
             (cv_collect_conses cv_p (cv_fst (cv_snd cv_v))))
          (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
                (cv_collect_conses_list3 (cv_collect_conses cv_p (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
                (cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv_fst (cv_snd (cv_snd cv_v)))))
             (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                (cv_collect_conses_list2 (cv_collect_conses cv_p (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))
                (cv_collect_conses
                   (cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_fst (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v))))))
       (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
          (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
                (cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v))))
                   (cv_fst (cv_snd (cv_snd cv_v)))) (cv_collect_conses_list cv_p (cv_snd (cv_snd cv_v))))
             (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_collect_conses cv_p (cv_snd (cv_snd cv_v))) cv_p))
          (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
             (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                   (let
                      cv0 =
                        cv$Pair (cv$Num 0) (cv$Pair (cv_snd (cv_fst (cv_snd cv_v))) (cv_LENGTH (cv_snd (cv_snd cv_v))))
                    in
                      cv_collect_conses_list (cv_if (cv_list_mem cv0 cv_p) cv_p (cv$Pair cv0 cv_p))
                        (cv_snd (cv_snd cv_v))) (cv_collect_conses_list cv_p (cv_snd (cv_snd cv_v)))) cv_p)
             (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
                (cv_collect_conses_list2 (cv_collect_conses cv_p (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))
                (cv_if (cv_ispair cv_v) (cv_collect_conses cv_p (cv_snd cv_v)) (cv$Num 0)))))) ∧
  (∀cv_v cv_p.
     cv_collect_conses_list cv_p cv_v =
     cv_if (cv_ispair cv_v) (cv_collect_conses_list (cv_collect_conses cv_p (cv_fst cv_v)) (cv_snd cv_v)) cv_p) ∧
  (∀cv_v cv_p.
     cv_collect_conses_list2 cv_p cv_v =
     cv_if (cv_ispair cv_v)
       (cv_if (cv_ispair (cv_fst cv_v))
          (cv_collect_conses_list2 (cv_collect_conses cv_p (cv_snd (cv_fst cv_v))) (cv_snd cv_v)) (cv$Num 0)) cv_p) ∧
  ∀cv_v cv_p.
    cv_collect_conses_list3 cv_p cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_ispair (cv_fst cv_v))
         (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
            (cv_collect_conses_list3 (cv_collect_conses cv_p (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd cv_v)) (cv$Num 0))
         (cv$Num 0)) cv_p -/
mutual
def cv_collect_conses : cv → cv → cv
  | cv_p, cv_v =>
    if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 13) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 14) (cv_fst cv_v)) then cv_collect_conses cv_p (cv_fst (cv_snd cv_v))
          else
            cv.Pair
              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_collect_conses (cv.Num 0) (cv_snd (cv_snd cv_v)))))
              cv_p
        else cv_collect_conses cv_p (cv_fst (cv_snd cv_v))
      else
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            cv_collect_conses_list3 (cv_collect_conses cv_p (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v))
          else cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))
        else
          if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
            cv_collect_conses_list2 (cv_collect_conses cv_p (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))
          else
            cv_collect_conses
              (cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_fst (cv_snd cv_v))
    else
      if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
            cv_collect_conses (cv_collect_conses cv_p (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv_v)))
          else cv_collect_conses_list cv_p (cv_snd (cv_snd cv_v))
        else if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then cv_collect_conses cv_p (cv_snd (cv_snd cv_v)) else cv_p
      else
        if h : c2b (cv_lt (cv.Num 1) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
            if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
              let cv0 := cv.Pair (cv.Num 0) (cv.Pair (cv_snd (cv_fst (cv_snd cv_v))) (cv_LENGTH (cv_snd (cv_snd cv_v))));
              cv_collect_conses_list (cv_if (cv_list_mem cv0 cv_p) cv_p (cv.Pair cv0 cv_p)) (cv_snd (cv_snd cv_v))
            else cv_collect_conses_list cv_p (cv_snd (cv_snd cv_v))
          else cv_p
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst cv_v)) then
            cv_collect_conses_list2 (cv_collect_conses cv_p (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd cv_v))
          else if h : c2b (cv_ispair cv_v) then cv_collect_conses cv_p (cv_snd cv_v) else cv.Num 0
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_collect_conses_list : cv → cv → cv
  | cv_p, cv_v =>
    if h : c2b (cv_ispair cv_v) then cv_collect_conses_list (cv_collect_conses cv_p (cv_fst cv_v)) (cv_snd cv_v) else cv_p
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_collect_conses_list2 : cv → cv → cv
  | cv_p, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv_collect_conses_list2 (cv_collect_conses cv_p (cv_snd (cv_fst cv_v))) (cv_snd cv_v)
      else cv.Num 0
    else cv_p
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_collect_conses_list3 : cv → cv → cv
  | cv_p, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
          cv_collect_conses_list3 (cv_collect_conses cv_p (cv_snd (cv_snd (cv_fst cv_v)))) (cv_snd cv_v)
        else cv.Num 0
      else cv.Num 0
    else cv_p
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_v cv_cenv.
    cv_do_con_checks cv_cenv cv_v =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
         (cv_if
            (let
               cv0 = cv_namespace_nsOpen (cv_fst (cv_snd (cv_fst cv_v))) cv_cenv
             in
               cv_if (cv_ispair cv0)
                 (cv_do_con_checks (cv_namespace_nsAppend (cv_snd cv0) cv_cenv) (cv_snd (cv_snd (cv_fst cv_v))))
                 (cv$Num 0)) (cv_do_con_checks cv_cenv (cv_snd cv_v)) (cv$Num 0))
         (cv_if (cv_ispair (cv_fst cv_v))
            (cv_if
               (cv_semanticPrimitives_do_con_check cv_cenv (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_fst cv_v))))
                  (cv_snd (cv_snd (cv_fst cv_v)))) (cv_do_con_checks cv_cenv (cv_snd cv_v)) (cv$Num 0)) (cv$Num 0)))
      (cv$Num 1) -/
def cv_do_con_checks (cv_cenv : cv) (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v)))
      (cv_if
        (let cv0 := cv_namespace_nsOpen (cv_fst (cv_snd (cv_fst cv_v))) cv_cenv;
        cv_if (cv_ispair cv0)
          (cv_do_con_checks (cv_namespace_nsAppend (cv_snd cv0) cv_cenv) (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Num 0))
        (cv_do_con_checks cv_cenv (cv_snd cv_v)) (cv.Num 0))
      (cv_if (cv_ispair (cv_fst cv_v))
        (cv_if
          (cv_semanticPrimitives_do_con_check cv_cenv (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_fst cv_v))))
            (cv_snd (cv_snd (cv_fst cv_v))))
          (cv_do_con_checks cv_cenv (cv_snd cv_v)) (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 1)

/- HOL4: (∀cv_v cv_env_c.
     cv_evaluate_dec_check_cons_dec_list cv_env_c cv_v =
     cv_if (cv_ispair cv_v)
       (let
          cv0 = cv_evaluate_dec_check_cons_dec cv_env_c (cv_fst cv_v)
        in
          cv_if (cv_ispair cv0)
            (let
               cv1 = cv_evaluate_dec_check_cons_dec_list (cv_namespace_nsAppend (cv_snd cv0) cv_env_c) (cv_snd cv_v)
             in
               cv_if (cv_ispair cv1) (cv$Pair (cv$Num 1) (cv_namespace_nsAppend (cv_snd cv1) (cv_snd cv0))) (cv$Num 0))
            (cv$Num 0)) (cv$Pair (cv$Num 1) (cv_namespace_nsEmpty (cv$Num 0)))) ∧
  ∀cv_v cv_env_c.
    cv_evaluate_dec_check_cons_dec cv_env_c cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
      (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
            (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v)) (cv_namespace_nsOpen (cv_snd (cv_snd cv_v)) cv_env_c)
               (cv$Pair (cv$Num 1) (cv_namespace_nsEmpty (cv$Num 0))))
            (let
               cv0 = cv_evaluate_dec_check_cons_dec_list cv_env_c (cv_fst (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0)
                 (cv_evaluate_dec_check_cons_dec_list (cv_namespace_nsAppend (cv_snd cv0) cv_env_c)
                    (cv_snd (cv_snd cv_v))) (cv$Num 0)))
         (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
            (let
               cv0 = cv_evaluate_dec_check_cons_dec_list cv_env_c (cv_snd (cv_snd cv_v))
             in
               cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv_namespace_nsLift (cv_fst (cv_snd cv_v)) (cv_snd cv0)))
                 (cv$Num 0))
            (cv$Pair (cv$Num 1)
               (cv_namespace_nsSing (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv$Pair (cv_LENGTH (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 1) (cv$Num 0)))))))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 1) (cv_namespace_nsEmpty (cv$Num 0)))
            (cv$Pair (cv$Num 1) (cv_semanticPrimitives_build_tdefs (cv$Num 0) (cv_snd (cv_snd cv_v)))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
            (cv_if (cv_do_con_checks cv_env_c (cv_collect_conses_list3 (cv$Num 0) (cv_snd (cv_snd cv_v))))
               (cv$Pair (cv$Num 1) (cv_namespace_nsEmpty (cv$Num 0))) (cv$Num 0))
            (cv_if (cv_ispair cv_v)
               (cv_if (cv_do_con_checks cv_env_c (cv_collect_conses (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv$Pair (cv$Num 1) (cv_namespace_nsEmpty (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))) -/
mutual
def cv_evaluate_dec_check_cons_dec_list : cv → cv → cv
  | cv_env_c, cv_v =>
    if h : c2b (cv_ispair cv_v) then
      let cv0 := cv_evaluate_dec_check_cons_dec cv_env_c (cv_fst cv_v);
      if h : c2b (cv_ispair cv0) then
        let cv1 := cv_evaluate_dec_check_cons_dec_list (cv_namespace_nsAppend (cv_snd cv0) cv_env_c) (cv_snd cv_v);
        cv_if (cv_ispair cv1) (cv.Pair (cv.Num 1) (cv_namespace_nsAppend (cv_snd cv1) (cv_snd cv0))) (cv.Num 0)
      else cv.Num 0
    else cv.Pair (cv.Num 1) (cv_namespace_nsEmpty (cv.Num 0))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
def cv_evaluate_dec_check_cons_dec : cv → cv → cv
  | cv_env_c, cv_v =>
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 5) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
          cv_if (cv_lt (cv.Num 7) (cv_fst cv_v)) (cv_namespace_nsOpen (cv_snd (cv_snd cv_v)) cv_env_c)
            (cv.Pair (cv.Num 1) (cv_namespace_nsEmpty (cv.Num 0)))
        else
          let cv0 := cv_evaluate_dec_check_cons_dec_list cv_env_c (cv_fst (cv_snd cv_v));
          if h : c2b (cv_ispair cv0) then
            cv_evaluate_dec_check_cons_dec_list (cv_namespace_nsAppend (cv_snd cv0) cv_env_c) (cv_snd (cv_snd cv_v))
          else cv.Num 0
      else
        if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
          let cv0 := cv_evaluate_dec_check_cons_dec_list cv_env_c (cv_snd (cv_snd cv_v));
          cv_if (cv_ispair cv0) (cv.Pair (cv.Num 1) (cv_namespace_nsLift (cv_fst (cv_snd cv_v)) (cv_snd cv0))) (cv.Num 0)
        else
          cv.Pair (cv.Num 1)
            (cv_namespace_nsSing (cv_fst (cv_snd (cv_snd cv_v)))
              (cv.Pair (cv_LENGTH (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 1) (cv.Num 0))))
    else
      cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 1) (cv_namespace_nsEmpty (cv.Num 0)))
          (cv.Pair (cv.Num 1) (cv_semanticPrimitives_build_tdefs (cv.Num 0) (cv_snd (cv_snd cv_v)))))
        (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv_if (cv_do_con_checks cv_env_c (cv_collect_conses_list3 (cv.Num 0) (cv_snd (cv_snd cv_v))))
            (cv.Pair (cv.Num 1) (cv_namespace_nsEmpty (cv.Num 0))) (cv.Num 0))
          (cv_if (cv_ispair cv_v)
            (cv_if (cv_do_con_checks cv_env_c (cv_collect_conses (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 1) (cv_namespace_nsEmpty (cv.Num 0))) (cv.Num 0))
            (cv.Num 0)))
  termination_by _ v => sizeOf v
  decreasing_by all_goals decreasing_with cv_less
end

/- HOL4: ∀cv_prog.
    cv_ml_prog_prog_syntax_ok cv_prog =
    cv_ispair
      (cv_evaluate_dec_check_cons_dec_list
         (cv$Pair
            (cv$Pair
               (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 58) (cv$Num 0))))
                  (cv$Pair (cv$Num 2)
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 58) (cv$Pair (cv$Num 58) (cv$Num 0))))
                           (cv$Pair (cv$Num 1) (cv$Num 1))))))
               (cv$Pair
                  (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 91) (cv$Pair (cv$Num 93) (cv$Num 0))))
                     (cv$Pair (cv$Num 0)
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 91) (cv$Pair (cv$Num 93) (cv$Num 0))))
                              (cv$Pair (cv$Num 1) (cv$Num 0))))))
                  (cv$Pair
                     (cv$Pair
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 84)
                              (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                        (cv$Pair (cv$Num 0)
                           (cv$Pair (cv$Num 0)
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 84)
                                       (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 101) (cv$Num 0))))))
                                 (cv$Pair (cv$Num 0) (cv$Num 1))))))
                     (cv$Pair
                        (cv$Pair
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 70)
                                 (cv$Pair (cv$Num 97)
                                    (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                           (cv$Pair (cv$Num 0)
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 70)
                                          (cv$Pair (cv$Num 97)
                                             (cv$Pair (cv$Num 108)
                                                (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0)))))))
                                    (cv$Pair (cv$Num 0) (cv$Num 0))))))
                        (cv$Pair
                           (cv$Pair
                              (cv$Pair (cv$Num 0)
                                 (cv$Pair (cv$Num 83)
                                    (cv$Pair (cv$Num 117)
                                       (cv$Pair (cv$Num 98)
                                          (cv$Pair (cv$Num 115)
                                             (cv$Pair (cv$Num 99)
                                                (cv$Pair (cv$Num 114)
                                                   (cv$Pair (cv$Num 105)
                                                      (cv$Pair (cv$Num 112) (cv$Pair (cv$Num 116) (cv$Num 0)))))))))))
                              (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 3))))
                           (cv$Pair
                              (cv$Pair
                                 (cv$Pair (cv$Num 0)
                                    (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))
                                 (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 2))))
                              (cv$Pair
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 67) (cv$Pair (cv$Num 104) (cv$Pair (cv$Num 114) (cv$Num 0)))))
                                    (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 1))))
                                 (cv$Pair
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 66)
                                             (cv$Pair (cv$Num 105)
                                                (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0))))))
                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Num 0)))) (cv$Num 0)))))))))
            (cv$Num 0)) cv_prog) -/
def cv_ml_prog_prog_syntax_ok (cv_prog : cv) : cv :=
  cv_ispair
    (cv_evaluate_dec_check_cons_dec_list
      (cv.Pair
        (cv.Pair
          (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 58) (cv.Num 0))))
            (cv.Pair (cv.Num 2)
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 58) (cv.Pair (cv.Num 58) (cv.Num 0))))
                  (cv.Pair (cv.Num 1) (cv.Num 1))))))
          (cv.Pair
            (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 91) (cv.Pair (cv.Num 93) (cv.Num 0))))
              (cv.Pair (cv.Num 0)
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 91) (cv.Pair (cv.Num 93) (cv.Num 0))))
                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
            (cv.Pair
              (cv.Pair
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 84) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                (cv.Pair (cv.Num 0)
                  (cv.Pair (cv.Num 0)
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 84)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 101) (cv.Num 0))))))
                      (cv.Pair (cv.Num 0) (cv.Num 1))))))
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 70)
                      (cv.Pair (cv.Num 97)
                        (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                  (cv.Pair (cv.Num 0)
                    (cv.Pair (cv.Num 0)
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 70)
                            (cv.Pair (cv.Num 97)
                              (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0)))))))
                        (cv.Pair (cv.Num 0) (cv.Num 0))))))
                (cv.Pair
                  (cv.Pair
                    (cv.Pair (cv.Num 0)
                      (cv.Pair (cv.Num 83)
                        (cv.Pair (cv.Num 117)
                          (cv.Pair (cv.Num 98)
                            (cv.Pair (cv.Num 115)
                              (cv.Pair (cv.Num 99)
                                (cv.Pair (cv.Num 114)
                                  (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 112) (cv.Pair (cv.Num 116) (cv.Num 0)))))))))))
                    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 3))))
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv.Num 0)
                        (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 2))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Pair (cv.Num 0)
                          (cv.Pair (cv.Num 67) (cv.Pair (cv.Num 104) (cv.Pair (cv.Num 114) (cv.Num 0)))))
                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 1))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Pair (cv.Num 0)
                            (cv.Pair (cv.Num 66)
                              (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))))
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Num 0))))
                        (cv.Num 0)))))))))
        (cv.Num 0))
      cv_prog)

/- HOL4: ∀cv_v0 cv_v. cv_misc_the cv_v0 cv_v = cv_if (cv_ispair cv_v) (cv_snd cv_v) cv_v0 -/
def cv_misc_the (cv_v0 : cv) (cv_v : cv) : cv := cv_if (cv_ispair cv_v) (cv_snd cv_v) cv_v0

/- HOL4: ∀cv_v0 cv_v cv_v1.
    cv_misc_find_index cv_v0 cv_v cv_v1 =
    cv_if (cv_ispair cv_v)
      (cv_if (cv_eq (cv_fst cv_v) cv_v0) (cv$Pair (cv$Num 1) cv_v1)
         (cv_misc_find_index cv_v0 (cv_snd cv_v) (cv_add cv_v1 (cv$Num 1)))) (cv$Num 0) -/
def cv_misc_find_index (cv_v0 : cv) (cv_v : cv) (cv_v1 : cv) : cv :=
  cv_if (cv_ispair cv_v)
    (cv_if (cv_eq (cv_fst cv_v) cv_v0) (cv.Pair (cv.Num 1) cv_v1)
      (cv_misc_find_index cv_v0 (cv_snd cv_v) (cv_add cv_v1 (cv.Num 1))))
    (cv.Num 0)

/- HOL4: ∀x_pt y_t1.
    mapi_lam_lam_LET_lam_option_CA x_pt y_t1 =
    mapi (λv1 v2. (let v3 = lookup v1 y_t1 in case v3 of NONE => v2 | SOME v4 => heu_max v2 v4)) x_pt -/
def mapi_lam_lam_LET_lam_option_CA (x_pt : spt (Nat × Nat × Nat × Nat × Nat)) (y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) : spt (Nat × Nat × Nat × Nat × Nat) :=
  mapi
    (fun v1 v2 =>
      let v3 := lookup v1 y_t1;
      match v3 with
      | none => v2
      | some v4 => heu_max v2 v4)
    x_pt

/- HOL4: ∀x_v x_i y_y_t1.
    mapi0_lam_lam_LET_lam_option_C x_v x_i y_y_t1 =
    mapi0 (λv0 v1. (let v2 = lookup v0 y_y_t1 in case v2 of NONE => v1 | SOME v3 => heu_max v1 v3)) x_i x_v -/
def mapi0_lam_lam_LET_lam_option_C (x_v : spt (Nat × Nat × Nat × Nat × Nat)) (x_i : Nat) (y_y_t1 : spt (Nat × Nat × Nat × Nat × Nat)) : spt (Nat × Nat × Nat × Nat × Nat) :=
  mapi0
    (fun v0 v1 =>
      let v2 := lookup v0 y_y_t1;
      match v2 with
      | none => v1
      | some v3 => heu_max v1 v3)
    x_i x_v

/- HOL4: ∀x_v y_colour. MAP_total_colour x_v y_colour = MAP (total_colour y_colour) x_v -/
def MAP_total_colour (x_v : List Nat) (y_colour : spt Nat) : List Nat := MAP (total_colour y_colour) x_v

/- HOL4: ∀x_v y_colour. MAP_o_total_colour_FST_toAList x_v y_colour = MAP (total_colour y_colour ∘ FST) x_v -/
def MAP_o_total_colour_FST_toAList {α : Type} (x_v : List (Nat × α)) (y_colour : spt Nat) : List Nat :=
  MAP (total_colour y_colour ∘ Prod.fst) x_v

/- HOL4: ∀x_v. MAP_num_enc' x_v = MAP num_enc' x_v -/
def MAP_num_enc' (x_v : List Nat) : List num_tree := MAP num_enc' x_v

/- HOL4: ∀x_v. MAP_mlstring_enc' x_v = MAP mlstring_enc' x_v -/
def MAP_mlstring_enc' (x_v : List mlstring) : List num_tree := MAP mlstring_enc' x_v

/- HOL4: ∀x_v y_cs. MAP_lookup_eq x_v y_cs = MAP (lookup_eq y_cs) x_v -/
def MAP_lookup_eq (x_v : List Nat) (y_cs : copy_state) : List Nat := MAP (lookup_eq y_cs) x_v

/- HOL4: ∀x_v.
    MAP_lam_pair_CASE_lam_lam_pair x_v =
    MAP (λv0. case v0 of (v1,v3,v4) => if v3 ≤ v4 then (v1,v3,v4) else (v1,v4,v3)) x_v -/
def MAP_lam_pair_CASE_lam_lam_pair (x_v : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        match v2 with
        | (v3, v4) => if v3 ≤ v4 then (v1, v3, v4) else (v1, v4, v3))
    x_v

/- HOL4: ∀x_v y_l1.
    MAP_lam_pair_CASE_lam_lam_LET_ x_v y_l1 =
    MAP (λv0. case v0 of (v1,v2) => (let v3 = ALOOKUP y_l1 v2 in case v3 of NONE => (v1,v2) | SOME v4 => (v1,v4))) x_v -/
def MAP_lam_pair_CASE_lam_lam_LET_ (x_v : List (Nat × Nat)) (y_l1 : List (Nat × Nat)) : List (Nat × Nat) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) =>
        let v3 := ALOOKUP y_l1 v2;
        match v3 with
        | none => (v1, v2)
        | some v4 => (v1, v4))
    x_v

/- HOL4: ∀x_v y_colour.
    MAP_lam_pair_CASE_lam_lam___to x_v y_colour = MAP (λv0. case v0 of (v1,v2) => (total_colour y_colour v1,v2)) x_v -/
def MAP_lam_pair_CASE_lam_lam___to {α : Type} (x_v : List (Nat × α)) (y_colour : spt Nat) : List (Nat × α) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) => (total_colour y_colour v1, v2))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam__ x_v = MAP (λv4. case v4 of (v5,v6) => (v6,v5)) x_v -/
def MAP_lam_pair_CASE_lam_lam__ (x_v : List (Nat × Nat)) : List (Nat × Nat) :=
  MAP
    (fun v4 =>
      match v4 with
      | (v5, v6) => (v6, v5))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam___SO x_v = MAP (λv0. case v0 of (v1,v2) => (SOME v1,SOME v2)) x_v -/
def MAP_lam_pair_CASE_lam_lam___SO {α : Type} (x_v : List (α × α)) : List (Option α × Option α) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, v2) => (some v1, some v2))
    x_v

/- HOL4: ∀x_v y_v. MAP_lam_pair_CASE_lam_lam___ca x_v y_v = MAP (λv2. case v2 of (v3,v4) => (v3,canonicalRegs y_v v4)) x_v -/
def MAP_lam_pair_CASE_lam_lam___ca (x_v : List (Nat × Nat)) (y_v : knowledge) : List (Nat × Nat) :=
  MAP
    (fun v2 =>
      match v2 with
      | (v3, v4) => (v3, canonicalRegs y_v v4))
    x_v

/- HOL4: ∀x_v. MAP_lam_pair_CASE_lam_lam___ad x_v = MAP (λv0. case v0 of (v1,v2) => (adjust_var v1,())) x_v -/
def MAP_lam_pair_CASE_lam_lam___ad (x_v : List (Nat × Unit)) : List (Nat × Unit) :=
  MAP
    (fun v0 =>
      match v0 with
      | (v1, _) => (adjust_var v1, ()))
    x_v

/- HOL4: ∀x_v. MAP_lam_implode_APPEND_CONS_CH x_v = MAP (λv0. implode (STRCAT v0 "\n")) x_v -/
def MAP_lam_implode_APPEND_CONS_CH (x_v : List (List char)) : List mlstring :=
  MAP (fun v0 => implode (APPEND v0 (lit "\n"))) x_v

/- HOL4: ∀x_v. MAP_lam___one x_v = MAP (λv1. (v1,())) x_v -/
def MAP_lam___one (x_v : List Nat) : List (Nat × Unit) := MAP (fun v1 => (v1, ())) x_v

/- HOL4: ∀x_v. MAP_closLang_const_part_enc' x_v = MAP closLang_const_part_enc' x_v -/
def MAP_closLang_const_part_enc' (x_v : List const_part) : List num_tree := MAP closLang_const_part_enc' x_v

/- HOL4: ∀x_v. MAP_chr_enc' x_v = MAP chr_enc' x_v -/
def MAP_chr_enc' (x_v : List char) : List num_tree := MAP chr_enc' x_v

/- HOL4: ∀x_v y_data. MAP_canonicalRegs x_v y_data = MAP (canonicalRegs y_data) x_v -/
def MAP_canonicalRegs (x_v : List Nat) (y_data : knowledge) : List Nat := MAP (canonicalRegs y_data) x_v

/- HOL4: ∀x_v y_stamp x_i.
    list_mapi_0_lam_lam_pair_CASE_ x_v y_stamp x_i =
    list_mapi x_i (λv0 v1. case v1 of (v2,v3) => (v2,LENGTH v3,TypeStamp v2 y_stamp v0)) x_v -/
def list_mapi_0_lam_lam_pair_CASE_ {α : Type} (x_v : List (mlstring × List α)) (y_stamp : Nat) (x_i : Nat) : List (mlstring × Nat × stamp) :=
  list_mapi x_i
    (fun v0 v1 =>
      match v1 with
      | (v2, v3) => (v2, LENGTH v3, TypeStamp v2 y_stamp v0))
    x_v

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_unit x_xs = list_enc (prod_enc num_enc unit_enc) x_xs -/
def list_enc_prod_enc_num_enc_unit (x_xs : List (Nat × Unit)) : app_list Nat :=
  list_enc (prod_enc num_enc unit_enc) x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_sour x_xs = list_enc (prod_enc num_enc source_to_flat_environment_enc) x_xs -/
def list_enc_prod_enc_num_enc_sour (x_xs : List (Nat × environment)) : app_list Nat :=
  list_enc (prod_enc num_enc source_to_flat_environment_enc) x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_prod x_xs = list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc)) x_xs -/
def list_enc_prod_enc_num_enc_prod (x_xs : List (Nat × Nat × bvi.exp)) : app_list Nat :=
  list_enc (prod_enc num_enc (prod_enc num_enc bvi_exp_enc)) x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_prod_3 x_xs = list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)) x_xs -/
def list_enc_prod_enc_num_enc_prod_3 (x_xs : List (Nat × Nat × closLang.exp)) : app_list Nat :=
  list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)) x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_prod_2 x_xs = list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc)) x_xs -/
def list_enc_prod_enc_num_enc_prod_2 (x_xs : List (Nat × Nat × bvl.exp)) : app_list Nat :=
  list_enc (prod_enc num_enc (prod_enc num_enc bvl_exp_enc)) x_xs

/- HOL4: ∀x_xs.
    list_enc_prod_enc_num_enc_o_su x_xs =
    list_enc
      (prod_enc num_enc
         (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘
          (λv1. if wf v1 then INL (toAList v1) else INR v1))) x_xs -/
def list_enc_prod_enc_num_enc_o_su (x_xs : List (Nat × spt Nat)) : app_list Nat :=
  list_enc
    (prod_enc num_enc
      (sum_enc (list_enc (prod_enc num_enc num_enc)) (spt_enc'' num_enc) ∘ fun v1 =>
        if wf v1 then Sum.inl (toAList v1) else Sum.inr v1))
    x_xs

/- HOL4: ∀x_xs.
    list_enc_prod_enc_num_enc_o_su_2 x_xs =
    list_enc
      (prod_enc num_enc
         (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc))
            (spt_enc'' source_to_flat_environment_enc) ∘ (λv1. if wf v1 then INL (toAList v1) else INR v1))) x_xs -/
def list_enc_prod_enc_num_enc_o_su_2 (x_xs : List (Nat × spt environment)) : app_list Nat :=
  list_enc
    (prod_enc num_enc
      (sum_enc (list_enc (prod_enc num_enc source_to_flat_environment_enc)) (spt_enc'' source_to_flat_environment_enc) ∘
        fun v1 => if wf v1 then Sum.inl (toAList v1) else Sum.inr v1))
    x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_num_ x_xs = list_enc (prod_enc num_enc num_enc) x_xs -/
def list_enc_prod_enc_num_enc_num_ (x_xs : List (Nat × Nat)) : app_list Nat :=
  list_enc (prod_enc num_enc num_enc) x_xs

/- HOL4: ∀x_xs. list_enc_prod_enc_num_enc_clos x_xs = list_enc (prod_enc num_enc clos_known_val_approx_enc) x_xs -/
def list_enc_prod_enc_num_enc_clos (x_xs : List (Nat × val_approx)) : app_list Nat :=
  list_enc (prod_enc num_enc clos_known_val_approx_enc) x_xs

end backend_cv
