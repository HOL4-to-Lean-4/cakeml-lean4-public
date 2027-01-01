import CakeML.CvTranslator.Generated.BackendWordCv7
import CakeML.CvTranslator.Generated.CvStd
noncomputable section
open Classical
set_option linter.unusedVariables false
set_option maxRecDepth 100000

/-! `backend_x64_cv`: the functions that HOL4's cv translator generated for the x64 compiler. Written from HOL4's equations by a program. -/
namespace backend_x64_cv
open HOL

/- HOL4: cv_v2n_custom cv_acc cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_fst cv_v) (cv_v2n_custom (cv_add (cv_mul (cv$Num 2) cv_acc) (cv$Num 1)) (cv_snd cv_v))
     (cv_v2n_custom (cv_mul (cv$Num 2) cv_acc) (cv_snd cv_v))) cv_acc -/
def _root_.cv_std.cv_v2n_custom (cv_acc cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_fst cv_v) then
      cv_std.cv_v2n_custom (cv_add (cv_mul (cv.Num 2) cv_acc) (cv.Num 1)) (cv_snd cv_v)
    else
      cv_std.cv_v2n_custom (cv_mul (cv.Num 2) cv_acc) (cv_snd cv_v)
  else
    cv_acc
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_word_lt w1 w2 msb1 msb2 = cv_if (cv_eq msb1 msb2) (cv_lt w1 w2) (cv_if msb1 (cv$Num 1) (cv_sub (cv$Num 1) msb2)) -/
def _root_.cv_prim.cv_word_lt (w1 w2 msb1 msb2 : cv) : cv :=
  cv_if (cv_eq msb1 msb2) (cv_lt w1 w2) (cv_if msb1 (cv.Num 1) (cv_sub (cv.Num 1) msb2))

/- HOL4: cv_sec_length cv_v cv_k =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v)))
     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v))) (cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
        (cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
     (cv_if (cv_ispair (cv_fst cv_v)) (cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))) (cv$Num 0))) cv_k -/
def cv_sec_length (cv_v cv_k : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v))) then
      if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v))) then
        cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
      else
        cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
    else
      if h : c2b (cv_ispair (cv_fst cv_v)) then
        cv_sec_length (cv_snd cv_v) (cv_add cv_k (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
      else
        cv.Num 0
  else
    cv_k
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_get_symbols cv_pos cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_fst cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
        (let
           cv0 = cv_sec_length (cv_fst (cv_snd (cv_fst cv_v))) (cv$Num 0)
         in
           cv$Pair (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv$Pair cv_pos cv0)) (cv_get_symbols (cv_add cv_pos cv0) (cv_snd cv_v)))
        (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_get_symbols (cv_pos cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_ispair (cv_fst cv_v)) then
      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst cv_v)))) then
        let cv2 := cv_sec_length (cv_fst (cv_snd (cv_fst cv_v))) (cv.Num 0)
        cv.Pair
          (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv.Pair cv_pos cv2))
          (cv_get_symbols (cv_add cv_pos cv2) (cv_snd cv_v))
      else
        cv.Num 0
    else
      cv.Num 0
  else
    cv.Num 0
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_reg_ok_x64 cv_r =
cv_if (cv_lt cv_r (cv$Num 16)) (cv_if (cv_sub (cv$Num 1) (cv_eq cv_r (cv$Num 4))) (cv_sub (cv$Num 1) (cv_eq cv_r (cv$Num 5))) (cv$Num 0)) (cv$Num 0) -/
def cv_reg_ok_x64 (cv_r : cv) : cv :=
  cv_if
    (cv_lt cv_r (cv.Num 16))
    (cv_if (cv_sub (cv.Num 1) (cv_eq cv_r (cv.Num 4))) (cv_sub (cv.Num 1) (cv_eq cv_r (cv.Num 5))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_reg_imm_ok_x64 cv_b cv_v =
cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
  (cv_if (cv_if (cv_eq cv_b (cv$Pair (cv$Num 0) (cv$Num 4))) (cv_eq (cv_snd cv_v) (cv_int_neg (cv$Num 1))) (cv$Num 0)) (cv$Num 1)
     (cv_if (cv_if (cv_int_lt (cv_snd cv_v) (cv_int_neg (cv$Num 2147483648))) (cv$Num 0) (cv$Num 1))
        (cv_if (cv_int_lt (cv$Num 2147483647) (cv_snd cv_v)) (cv$Num 0) (cv$Num 1)) (cv$Num 0)))
  (cv_if (cv_ispair cv_v) (cv_reg_ok_x64 (cv_snd cv_v)) (cv$Num 0)) -/
def cv_reg_imm_ok_x64 (cv_b cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if
      (cv_if (cv_eq cv_b (cv.Pair (cv.Num 0) (cv.Num 4))) (cv_eq (cv_snd cv_v) (cv_int_neg (cv.Num 1))) (cv.Num 0))
      (cv.Num 1)
      (cv_if
        (cv_if (cv_int_lt (cv_snd cv_v) (cv_int_neg (cv.Num 2147483648))) (cv.Num 0) (cv.Num 1))
        (cv_if (cv_int_lt (cv.Num 2147483647) (cv_snd cv_v)) (cv.Num 0) (cv.Num 1))
        (cv.Num 0)))
    (cv_if (cv_ispair cv_v) (cv_reg_ok_x64 (cv_snd cv_v)) (cv.Num 0))

/- HOL4: cv_cmp_ok_x64 cv_cmp cv_r cv_ri = cv_if (cv_reg_ok_x64 cv_r) (cv_reg_imm_ok_x64 (cv$Pair (cv$Num 1) cv_cmp) cv_ri) (cv$Num 0) -/
def cv_cmp_ok_x64 (cv_cmp cv_r cv_ri : cv) : cv :=
  cv_if (cv_reg_ok_x64 cv_r) (cv_reg_imm_ok_x64 (cv.Pair (cv.Num 1) cv_cmp) cv_ri) (cv.Num 0)

/- HOL4: cv_arch_wordsize cv_v =
cv_if (cv_lt (cv$Num 2) cv_v) (cv_if (cv_lt (cv$Num 3) cv_v) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 1) (cv$Num 0)) (cv$Num 1))
  (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)) -/
def cv_arch_wordsize (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 2) cv_v)
    (cv_if (cv_lt (cv.Num 3) cv_v) (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 1) (cv.Num 0)) (cv.Num 1))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))

/- HOL4: cv_fp_ok_x64 cv_v =
cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
           (cv_if (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0))
           (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0)))
        (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                 (cv_if (cv_eq (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv$Num 32))
                    (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 1)) (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0))
              (cv$Num 0))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if
                 (cv_if (cv_eq (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv$Num 32))
                    (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
                       (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 1)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8))
                 (cv$Num 0)) (cv$Num 0))))
     (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
           (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
           (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8))
              (cv_if (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
           (cv$Num 0))))
  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
           (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8))
              (cv_if (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
           (cv$Num 0))
        (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0))
           (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))))
     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
           (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv$Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv$Num 0)) (cv$Num 0)))
        (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
           (cv_if (cv_ispair cv_v)
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
                 (cv_if (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 8)) (cv$Num 0)) (cv$Num 0))
              (cv$Num 0))))) -/
def cv_fp_ok_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 7) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 11) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 13) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 14) (cv_fst cv_v))
          (cv_if (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0))
          (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0)))
        (cv_if
          (cv_lt (cv.Num 12) (cv_fst cv_v))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if
              (cv_if
                (cv_eq (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) (cv.Num 32))
                (cv_if
                  (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd cv_v))))
                  (cv.Num 0))
                (cv.Num 1))
              (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_if
                (cv_eq (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) (cv.Num 32))
                (cv_if
                  (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Num 0))
                (cv.Num 1))
              (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0))))
      (cv_if
        (cv_lt (cv.Num 9) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 10) (cv_fst cv_v))
          (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0))
          (cv.Num 0))
        (cv_if
          (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_if
            (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8))
            (cv_if
              (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))))
    (cv_if
      (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 5) (cv_fst cv_v))
        (cv_if
          (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_if
            (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8))
            (cv_if
              (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv_if
          (cv_lt (cv.Num 4) (cv_fst cv_v))
          (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0))
          (cv_if
            (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0))
            (cv.Num 0))))
      (cv_if
        (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if
            (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
            (cv_if (cv_lt (cv_fst (cv_snd cv_v)) (cv.Num 8)) (cv_lt (cv_snd (cv_snd cv_v)) (cv.Num 8)) (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0)))
        (cv_if
          (cv_lt (cv.Num 0) (cv_fst cv_v))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
              (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_ispair cv_v)
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if
                (cv_lt (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 8))
                (cv_lt (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 8))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)))))

/- HOL4: cv_arith_ok_x64 cv_v =
cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
                          (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0))
                             (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))
                                (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                                   (cv_sub (cv$Num 1) (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                          (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_if (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
     (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
        (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
              (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
  (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
           (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0))
              (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))
                 (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))
                    (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
                       (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 2))
                          (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
     (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
        (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_if
                       (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0))
                          (cv$Num 1))
                       (cv_if (cv_if (cv_int_lt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0) (cv$Num 1))
                          (cv_int_lt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))))
                          (cv$Num 0)) (cv$Num 0))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv_if (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
           (cv$Num 0))
        (cv_if (cv_ispair cv_v)
           (cv_if
              (cv_if (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1)
                 (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 3))
                    (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv_reg_imm_ok_x64 (cv$Pair (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)) (cv$Num 0))
              (cv$Num 0)) (cv$Num 0)))) -/
def cv_arith_ok_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 4) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 6) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 8) (cv_fst cv_v))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_if
                  (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if
                    (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_if
                      (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0))
                      (cv_if
                        (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2))
                        (cv_if
                          (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                          (cv_sub (cv.Num 1) (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2)))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_if
                  (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if
                    (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)))
        (cv_if
          (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if
        (cv_eq (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))))
        (cv_if
          (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)))
    (cv_if
      (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 2) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if
            (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0))
            (cv_if
              (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2))
              (cv_if
                (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))
                (cv_if
                  (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
                  (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_if
                  (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if
                    (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 2))
                    (cv_if
                      (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0))
                      (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0)))
        (cv.Num 0))
      (cv_if
        (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if
          (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_if
                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv_if
                  (cv_if
                    (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0))
                    (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0))
                    (cv.Num 1))
                  (cv_if
                    (cv_if (cv_int_lt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 0)) (cv.Num 0) (cv.Num 1))
                    (cv_int_lt
                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_if
                    (cv_reg_ok_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv_if
          (cv_ispair cv_v)
          (cv_if
            (cv_if
              (cv_eq (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Num 1)
              (cv_if
                (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 3))
                (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Pair (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                (cv.Num 0)))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv_reg_imm_ok_x64 (cv.Pair (cv.Num 0) (cv_fst (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                (cv.Num 0))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))))

/- HOL4: cv_inst_ok_x64 cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv_fp_ok_x64 (cv_snd cv_v))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
           (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                 (cv_asm_int_offset_ok (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_arith_ok_x64 (cv_snd cv_v)) (cv_reg_ok_x64 (cv_fst (cv_snd cv_v))))) (cv$Num 1) -/
def cv_inst_ok_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_lt (cv.Num 2) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 3) (cv_fst cv_v))
        (cv_fp_ok_x64 (cv_snd cv_v))
        (cv_if
          (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if
            (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd cv_v))))
            (cv_if
              (cv_reg_ok_x64 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (backend_cv.cv_asm_int_offset_ok
                (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv_arith_ok_x64 (cv_snd cv_v)) (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))))
    (cv.Num 1)

/- HOL4: cv_asm_ok_x64 cv_v =
cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
        (cv_if (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
           (cv_asm_offset_ok (cv$Num 0) (cv$Pair (cv_int_neg (cv$Num 2147483641)) (cv$Num 2147483654)) (cv_snd (cv_snd cv_v))) (cv$Num 0))
        (cv_reg_ok_x64 (cv_snd cv_v))) (cv$Num 0))
  (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
        (cv_if (cv_asm_offset_ok (cv$Num 0) (cv$Pair (cv_int_neg (cv$Num 2147483635)) (cv$Num 2147483652)) (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
           (cv_cmp_ok_x64 (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0))
        (cv_asm_offset_ok (cv$Num 0) (cv$Pair (cv_int_neg (cv$Num 2147483635)) (cv$Num 2147483652)) (cv_snd cv_v)))
     (cv_if (cv_ispair cv_v) (cv_inst_ok_x64 (cv_snd cv_v)) (cv$Num 0))) -/
def cv_asm_ok_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv_if
          (cv_reg_ok_x64 (cv_fst (cv_snd cv_v)))
          (backend_cv.cv_asm_offset_ok
            (cv.Num 0)
            (cv.Pair (cv_int_neg (cv.Num 2147483641)) (cv.Num 2147483654))
            (cv_snd (cv_snd cv_v)))
          (cv.Num 0))
        (cv_reg_ok_x64 (cv_snd cv_v)))
      (cv.Num 0))
    (cv_if
      (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if
          (backend_cv.cv_asm_offset_ok
            (cv.Num 0)
            (cv.Pair (cv_int_neg (cv.Num 2147483635)) (cv.Num 2147483652))
            (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv_cmp_ok_x64 (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
          (cv.Num 0))
        (backend_cv.cv_asm_offset_ok (cv.Num 0) (cv.Pair (cv_int_neg (cv.Num 2147483635)) (cv.Num 2147483652)) (cv_snd cv_v)))
      (cv_if (cv_ispair cv_v) (cv_inst_ok_x64 (cv_snd cv_v)) (cv.Num 0)))

/- HOL4: cv_line_ok_light_x64 cv_v =
cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
     (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
           (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_fst (cv_snd cv_v)))) (cv_asm_ok_x64 (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
                 (cv_asm_ok_x64
                    (cv_lab_to_target_lab_inst (cv_fst (cv_snd (cv_snd cv_v)))
                       (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))) (cv$Num 0))
           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_asm_ok_x64
                 (cv_lab_to_target_lab_inst (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
              (cv_asm_ok_x64 (cv_lab_to_target_lab_inst (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_v))))))))
        (cv_asm_ok_x64 (cv$Pair (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 1)) (cv_if (cv_ispair cv_v) (cv$Num 1) (cv$Num 0)) -/
def cv_line_ok_light_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if
        (cv_ispair (cv_fst (cv_snd cv_v)))
        (cv_if
          (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd cv_v))))
          (cv_if
            (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd cv_v))))
            (cv_if
              (cv_lt (cv.Num 3) (cv_fst (cv_fst (cv_snd cv_v))))
              (cv_asm_ok_x64 (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))))
              (cv_asm_ok_x64
                (backend_cv.cv_lab_to_target_lab_inst
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))
            (cv.Num 0))
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
            (cv_asm_ok_x64
              (backend_cv.cv_lab_to_target_lab_inst
                (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))))))))
            (cv_asm_ok_x64
              (backend_cv.cv_lab_to_target_lab_inst
                (cv_fst (cv_snd (cv_snd cv_v)))
                (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_v))))))))
        (cv_asm_ok_x64 (cv.Pair (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))))
      (cv.Num 1))
    (cv_if (cv_ispair cv_v) (cv.Num 1) (cv.Num 0))

/- HOL4: cv_EVERY_line_ok_light_x64 cv_x_v =
cv_if (cv_ispair cv_x_v) (cv_if (cv_line_ok_light_x64 (cv_fst cv_x_v)) (cv_EVERY_line_ok_light_x64 (cv_snd cv_x_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_line_ok_light_x64 (cv_x_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    if h : c2b (cv_line_ok_light_x64 (cv_fst cv_x_v)) then (cv_EVERY_line_ok_light_x64 (cv_snd cv_x_v)) else (cv.Num 0)
  else
    cv.Num 1
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_sec_ok_light_x64 cv_v = cv_if (cv_ispair cv_v) (cv_EVERY_line_ok_light_x64 (cv_fst (cv_snd cv_v))) (cv$Num 0) -/
def cv_sec_ok_light_x64 (cv_v : cv) : cv :=
  cv_if (cv_ispair cv_v) (cv_EVERY_line_ok_light_x64 (cv_fst (cv_snd cv_v))) (cv.Num 0)

/- HOL4: cv_EVERY_sec_ok_light_x64 cv_x_v =
cv_if (cv_ispair cv_x_v) (cv_if (cv_sec_ok_light_x64 (cv_fst cv_x_v)) (cv_EVERY_sec_ok_light_x64 (cv_snd cv_x_v)) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_sec_ok_light_x64 (cv_x_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    if h : c2b (cv_sec_ok_light_x64 (cv_fst cv_x_v)) then (cv_EVERY_sec_ok_light_x64 (cv_snd cv_x_v)) else (cv.Num 0)
  else
    cv.Num 1
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_not_byte cv_sz = cv_if (cv_ispair cv_sz) (cv$Num 0) (cv$Num 1) -/
def cv_not_byte (cv_sz : cv) : cv :=
  cv_if (cv_ispair cv_sz) (cv.Num 0) (cv.Num 1)

/- HOL4: cv_is_rax cv_rm =
cv_if (cv_lt (cv$Num 0) (cv_fst cv_rm))
  (cv_if (cv_lt (cv$Num 7) (cv_snd cv_rm)) (cv$Num 0)
     (cv_if (cv_lt (cv$Num 3) (cv_snd cv_rm)) (cv$Num 0)
        (cv_if (cv_lt (cv$Num 1) (cv_snd cv_rm)) (cv$Num 0) (cv_if (cv_lt (cv$Num 0) (cv_snd cv_rm)) (cv$Num 0) (cv$Num 1))))) (cv$Num 0) -/
def cv_is_rax (cv_rm : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 0) (cv_fst cv_rm))
    (cv_if
      (cv_lt (cv.Num 7) (cv_snd cv_rm))
      (cv.Num 0)
      (cv_if
        (cv_lt (cv.Num 3) (cv_snd cv_rm))
        (cv.Num 0)
        (cv_if (cv_lt (cv.Num 1) (cv_snd cv_rm)) (cv.Num 0) (cv_if (cv_lt (cv.Num 0) (cv_snd cv_rm)) (cv.Num 0) (cv.Num 1)))))
    (cv.Num 0)

/- HOL4: cv_rex_prefix cv_rex =
cv_if (cv_eq cv_rex (cv$Num 0)) (cv$Num 0) (cv$Pair (cv_add (cv_mul (cv$Num 4) (cv_exp (cv$Num 2) (cv$Num 4))) cv_rex) (cv$Num 0)) -/
def cv_rex_prefix (cv_rex : cv) : cv :=
  cv_if
    (cv_eq cv_rex (cv.Num 0))
    (cv.Num 0)
    (cv.Pair (cv_add (cv_mul (cv.Num 4) (cv_exp (cv.Num 2) (cv.Num 4))) cv_rex) (cv.Num 0))

/- HOL4: cv_e_imm8 cv_imm =
cv_if
  (cv_if (cv_sub (cv$Num 1) (cv_word_lt cv_imm (cv$Num 18446744073709551488) (cv_div cv_imm (cv$Num 9223372036854775808)) (cv$Num 1)))
     (cv_sub (cv$Num 1) (cv_word_lt (cv$Num 127) cv_imm (cv$Num 0) (cv_div cv_imm (cv$Num 9223372036854775808)))) (cv$Num 0))
  (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 8) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 256))
     (cv$Num 0)) (cv$Num 0) -/
def cv_e_imm8 (cv_imm : cv) : cv :=
  cv_if
    (cv_if
      (cv_sub
        (cv.Num 1)
        (cv_prim.cv_word_lt cv_imm (cv.Num 18446744073709551488) (cv_div cv_imm (cv.Num 9223372036854775808)) (cv.Num 1)))
      (cv_sub (cv.Num 1) (cv_prim.cv_word_lt (cv.Num 127) cv_imm (cv.Num 0) (cv_div cv_imm (cv.Num 9223372036854775808))))
      (cv.Num 0))
    (cv.Pair
      (cv_mod
        (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 8) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 0)))
        (cv.Num 256))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_e_imm32 cv_imm =
cv_if
  (cv_if (cv_sub (cv$Num 1) (cv_word_lt cv_imm (cv$Num 18446744071562067968) (cv_div cv_imm (cv$Num 9223372036854775808)) (cv$Num 1)))
     (cv_sub (cv$Num 1) (cv_word_lt (cv$Num 2147483647) cv_imm (cv$Num 0) (cv_div cv_imm (cv$Num 9223372036854775808)))) (cv$Num 0))
  (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 8) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 256))
     (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 16) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 8))) (cv$Num 256))
        (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 24) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 16))) (cv$Num 256))
           (cv$Pair
              (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 32) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 24))) (cv$Num 256))
              (cv$Num 0))))) (cv$Num 0) -/
def cv_e_imm32 (cv_imm : cv) : cv :=
  cv_if
    (cv_if
      (cv_sub
        (cv.Num 1)
        (cv_prim.cv_word_lt cv_imm (cv.Num 18446744071562067968) (cv_div cv_imm (cv.Num 9223372036854775808)) (cv.Num 1)))
      (cv_sub (cv.Num 1) (cv_prim.cv_word_lt (cv.Num 2147483647) cv_imm (cv.Num 0) (cv_div cv_imm (cv.Num 9223372036854775808))))
      (cv.Num 0))
    (cv.Pair
      (cv_mod
        (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 8) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 0)))
        (cv.Num 256))
      (cv.Pair
        (cv_mod
          (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 16) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 8)))
          (cv.Num 256))
        (cv.Pair
          (cv_mod
            (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 24) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 16)))
            (cv.Num 256))
          (cv.Pair
            (cv_mod
              (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 32) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 24)))
              (cv.Num 256))
            (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: cv_e_imm_8_32 cv_imm =
(let
   cv0 = cv_e_imm8 cv_imm
 in
   cv_if (cv_ispair cv0) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv_snd cv0)))
     (let cv1 = cv_e_imm32 cv_imm in cv_if (cv_ispair cv1) (cv$Pair (cv$Num 4) (cv$Pair (cv_fst cv1) (cv_snd cv1))) (cv$Pair (cv$Num 8) (cv$Num 0)))) -/
def cv_e_imm_8_32 (cv_imm : cv) : cv :=
  let cv1 := cv_e_imm8 cv_imm
  cv_if
    (cv_ispair cv1)
    (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv1) (cv_snd cv1)))
    (let cv2 := cv_e_imm32 cv_imm
     cv_if (cv_ispair cv2) (cv.Pair (cv.Num 4) (cv.Pair (cv_fst cv2) (cv_snd cv2))) (cv.Pair (cv.Num 8) (cv.Num 0)))

/- HOL4: cv_Zreg2num cv_v =
cv_if (cv_lt (cv$Num 7) cv_v)
  (cv_if (cv_lt (cv$Num 11) cv_v)
     (cv_if (cv_lt (cv$Num 13) cv_v) (cv_if (cv_lt (cv$Num 14) cv_v) (cv$Num 15) (cv$Num 14)) (cv_if (cv_lt (cv$Num 12) cv_v) (cv$Num 13) (cv$Num 12)))
     (cv_if (cv_lt (cv$Num 9) cv_v) (cv_if (cv_lt (cv$Num 10) cv_v) (cv$Num 11) (cv$Num 10)) (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Num 9) (cv$Num 8))))
  (cv_if (cv_lt (cv$Num 3) cv_v)
     (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 7) (cv$Num 6)) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 5) (cv$Num 4)))
     (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)))) -/
def cv_Zreg2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 7) cv_v)
    (cv_if
      (cv_lt (cv.Num 11) cv_v)
      (cv_if
        (cv_lt (cv.Num 13) cv_v)
        (cv_if (cv_lt (cv.Num 14) cv_v) (cv.Num 15) (cv.Num 14))
        (cv_if (cv_lt (cv.Num 12) cv_v) (cv.Num 13) (cv.Num 12)))
      (cv_if
        (cv_lt (cv.Num 9) cv_v)
        (cv_if (cv_lt (cv.Num 10) cv_v) (cv.Num 11) (cv.Num 10))
        (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Num 9) (cv.Num 8))))
    (cv_if
      (cv_lt (cv.Num 3) cv_v)
      (cv_if
        (cv_lt (cv.Num 5) cv_v)
        (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 7) (cv.Num 6))
        (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 5) (cv.Num 4)))
      (cv_if
        (cv_lt (cv.Num 1) cv_v)
        (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
        (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))))

/- HOL4: cv_e_ModRM cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
     (let
        cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_snd cv_v))) (cv$Num 16)
      in
        cv$Pair (cv$Num 1)
          (cv$Pair
             (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                (cv_add
                   (cv_mul
                      (cv_mod (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 3)))
                         (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2)))
                   (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 1)))
                      (cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)))))
             (cv$Pair
                (cv_add (cv_mul (cv$Num 3) (cv_exp (cv$Num 2) (cv$Num 6)))
                   (cv_add
                      (cv_mul
                         (cv_mod (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0)))
                            (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3)))
                      (cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8))))
                (cv$Num 0))))
     (cv_if (cv_ispair (cv_snd cv_v))
        (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
                 (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       (let
                          cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 16);
                          cv1 = cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 16);
                          cv2 =
                            cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8);
                          cv3 =
                            cv_if
                              (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv_sub (cv$Num 1) (cv_eq cv2 (cv$Num 5))) (cv$Num 0))
                              (cv$Pair (cv$Num 0) (cv$Num 0)) (cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        in
                          cv_if (cv_ispair cv3)
                            (cv_if
                               (cv_if (cv_eq (cv_fst cv3) (cv$Num 0)) (cv$Num 1)
                                  (cv_if (cv_eq (cv_fst cv3) (cv$Num 1)) (cv$Num 1) (cv_eq (cv_fst cv3) (cv$Num 4))))
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair
                                     (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                                        (cv_add
                                           (cv_mul
                                              (cv_mod
                                                 (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                    (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2)))
                                           (cv_add
                                              (cv_mul
                                                 (cv_mod
                                                    (cv_div (cv_mod cv1 (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                       (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 1)))
                                              (cv_mod
                                                 (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                    (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)))))
                                     (cv_APPEND
                                        (cv$Pair
                                           (cv_add
                                              (cv_mul
                                                 (cv_if (cv_sub (cv_fst cv3) (cv$Num 0)) (cv_if (cv_eq (cv_fst cv3) (cv$Num 1)) (cv$Num 1) (cv$Num 2))
                                                    (cv$Num 0)) (cv_exp (cv$Num 2) (cv$Num 6)))
                                              (cv_add
                                                 (cv_mul
                                                    (cv_mod
                                                       (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                          (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 4)))
                                           (cv$Pair
                                              (cv_add (cv_mul (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv_exp (cv$Num 2) (cv$Num 6)))
                                                 (cv_add
                                                    (cv_mul
                                                       (cv_mod
                                                          (cv_div (cv_mod cv1 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                             (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) cv2))
                                              (cv$Num 0))) (cv_snd cv3)))) (cv$Num 0)) (cv$Num 0))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                          (let
                             cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv$Num 16);
                             cv1 = cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                           in
                             cv_if (cv_ispair cv1)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair
                                     (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                                        (cv_add
                                           (cv_mul
                                              (cv_mod
                                                 (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                    (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2)))
                                           (cv_add
                                              (cv_mul
                                                 (cv_mod
                                                    (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                       (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 1))) (cv$Num 0))))
                                     (cv_APPEND
                                        (cv$Pair
                                           (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                              (cv_add
                                                 (cv_mul
                                                    (cv_mod
                                                       (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                          (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 4)))
                                           (cv$Pair
                                              (cv_add (cv_mul (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv_exp (cv$Num 2) (cv$Num 6)))
                                                 (cv_add
                                                    (cv_mul
                                                       (cv_mod
                                                          (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                             (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 5)))
                                              (cv$Num 0))) (cv$Pair (cv_fst cv1) (cv_snd cv1))))) (cv$Num 0)))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (let
                       cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 16);
                       cv1 = cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8);
                       cv2 =
                         cv_if
                           (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 0)) (cv_sub (cv$Num 1) (cv_eq cv1 (cv$Num 5))) (cv$Num 0))
                           (cv$Pair (cv$Num 0) (cv$Num 0)) (cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     in
                       cv_if (cv_ispair cv2)
                         (cv_if
                            (cv_if (cv_eq (cv_fst cv2) (cv$Num 0)) (cv$Num 1)
                               (cv_if (cv_eq (cv_fst cv2) (cv$Num 1)) (cv$Num 1) (cv_eq (cv_fst cv2) (cv$Num 4))))
                            (cv$Pair (cv$Num 1)
                               (cv$Pair
                                  (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                                     (cv_add
                                        (cv_mul
                                           (cv_mod
                                              (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2)))
                                        (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 1)))
                                           (cv_mod
                                              (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 3)))
                                              (cv$Num 2)))))
                                  (cv_APPEND
                                     (cv$Pair
                                        (cv_add
                                           (cv_mul
                                              (cv_if (cv_sub (cv_fst cv2) (cv$Num 0)) (cv_if (cv_eq (cv_fst cv2) (cv$Num 1)) (cv$Num 1) (cv$Num 2))
                                                 (cv$Num 0)) (cv_exp (cv$Num 2) (cv$Num 6)))
                                           (cv_add
                                              (cv_mul
                                                 (cv_mod
                                                    (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                       (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) cv1))
                                        (cv_if (cv_eq cv1 (cv$Num 4))
                                           (cv$Pair (cv_add (cv_mul (cv$Num 4) (cv_exp (cv$Num 2) (cv$Num 3))) cv1) (cv$Num 0)) (cv$Num 0)))
                                     (cv_snd cv2)))) (cv$Num 0)) (cv$Num 0))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                       (cv$Pair (cv$Num 1)
                          (cv$Pair
                             (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                                (cv_add
                                   (cv_mul
                                      (cv_mod
                                         (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                            (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2))) (cv$Num 0)))
                             (cv$Pair
                                (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                   (cv_add
                                      (cv_mul
                                         (cv_mod
                                            (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                               (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 5)))
                                (cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                       (let
                          cv0 = cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv_if (cv_ispair cv0)
                            (cv$Pair (cv$Num 1)
                               (cv$Pair
                                  (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 3)))
                                     (cv_add
                                        (cv_mul
                                           (cv_mod
                                              (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 4) (cv$Num 4))))
                                                 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 2))) (cv$Num 0)))
                                  (cv_APPEND
                                     (cv$Pair
                                        (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                           (cv_add
                                              (cv_mul
                                                 (cv_mod
                                                    (cv_div (cv_mod (cv_fst cv_v) (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                       (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 4)))
                                        (cv$Pair (cv$Num 37) (cv$Num 0))) (cv$Pair (cv_fst cv0) (cv_snd cv0))))) (cv$Num 0))))) (cv$Num 0)) (cv$Num 0))
        (cv$Num 0))) (cv$Num 0) -/
def cv_e_ModRM (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
      (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_snd cv_v))) (cv.Num 16)
       cv.Pair
         (cv.Num 1)
         (cv.Pair
           (cv_add
             (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
             (cv_add
               (cv_mul
                 (cv_mod
                   (cv_div
                     (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                     (cv_exp (cv.Num 2) (cv.Num 3)))
                   (cv.Num 2))
                 (cv_exp (cv.Num 2) (cv.Num 2)))
               (cv_add
                 (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 1)))
                 (cv_mod
                   (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 3)))
                   (cv.Num 2)))))
           (cv.Pair
             (cv_add
               (cv_mul (cv.Num 3) (cv_exp (cv.Num 2) (cv.Num 6)))
               (cv_add
                 (cv_mul
                   (cv_mod
                     (cv_div
                       (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                       (cv_exp (cv.Num 2) (cv.Num 0)))
                     (cv.Num 8))
                   (cv_exp (cv.Num 2) (cv.Num 3)))
                 (cv_mod
                   (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 0)))
                   (cv.Num 8))))
             (cv.Num 0))))
      (cv_if
        (cv_ispair (cv_snd cv_v))
        (cv_if
          (cv_ispair (cv_snd (cv_snd cv_v)))
          (cv_if
            (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
            (cv_if
              (cv_ispair (cv_fst (cv_snd (cv_snd cv_v))))
              (cv_if
                (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv_if
                  (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 16)
                   let cv2 := cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 16)
                   let cv3 := cv_mod
                       (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 0)))
                       (cv.Num 8)
                   let cv4 := cv_if
                       (cv_if
                         (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                         (cv_sub (cv.Num 1) (cv_eq cv3 (cv.Num 5)))
                         (cv.Num 0))
                       (cv.Pair (cv.Num 0) (cv.Num 0))
                       (cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                   cv_if
                     (cv_ispair cv4)
                     (cv_if
                       (cv_if
                         (cv_eq (cv_fst cv4) (cv.Num 0))
                         (cv.Num 1)
                         (cv_if (cv_eq (cv_fst cv4) (cv.Num 1)) (cv.Num 1) (cv_eq (cv_fst cv4) (cv.Num 4))))
                       (cv.Pair
                         (cv.Num 1)
                         (cv.Pair
                           (cv_add
                             (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
                             (cv_add
                               (cv_mul
                                 (cv_mod
                                   (cv_div
                                     (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                     (cv_exp (cv.Num 2) (cv.Num 3)))
                                   (cv.Num 2))
                                 (cv_exp (cv.Num 2) (cv.Num 2)))
                               (cv_add
                                 (cv_mul
                                   (cv_mod
                                     (cv_div
                                       (cv_mod cv2 (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                       (cv_exp (cv.Num 2) (cv.Num 3)))
                                     (cv.Num 2))
                                   (cv_exp (cv.Num 2) (cv.Num 1)))
                                 (cv_mod
                                   (cv_div
                                     (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                     (cv_exp (cv.Num 2) (cv.Num 3)))
                                   (cv.Num 2)))))
                           (cv_APPEND
                             (cv.Pair
                               (cv_add
                                 (cv_mul
                                   (cv_if
                                     (cv_sub (cv_fst cv4) (cv.Num 0))
                                     (cv_if (cv_eq (cv_fst cv4) (cv.Num 1)) (cv.Num 1) (cv.Num 2))
                                     (cv.Num 0))
                                   (cv_exp (cv.Num 2) (cv.Num 6)))
                                 (cv_add
                                   (cv_mul
                                     (cv_mod
                                       (cv_div
                                         (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                         (cv_exp (cv.Num 2) (cv.Num 0)))
                                       (cv.Num 8))
                                     (cv_exp (cv.Num 2) (cv.Num 3)))
                                   (cv.Num 4)))
                               (cv.Pair
                                 (cv_add
                                   (cv_mul (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv_exp (cv.Num 2) (cv.Num 6)))
                                   (cv_add
                                     (cv_mul
                                       (cv_mod
                                         (cv_div
                                           (cv_mod cv2 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                           (cv_exp (cv.Num 2) (cv.Num 0)))
                                         (cv.Num 8))
                                       (cv_exp (cv.Num 2) (cv.Num 3)))
                                     cv3))
                                 (cv.Num 0)))
                             (cv_snd cv4))))
                       (cv.Num 0))
                     (cv.Num 0))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (cv.Num 0)
                    (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))))) (cv.Num 16)
                     let cv2 := cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                     cv_if
                       (cv_ispair cv2)
                       (cv.Pair
                         (cv.Num 1)
                         (cv.Pair
                           (cv_add
                             (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
                             (cv_add
                               (cv_mul
                                 (cv_mod
                                   (cv_div
                                     (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                     (cv_exp (cv.Num 2) (cv.Num 3)))
                                   (cv.Num 2))
                                 (cv_exp (cv.Num 2) (cv.Num 2)))
                               (cv_add
                                 (cv_mul
                                   (cv_mod
                                     (cv_div
                                       (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                       (cv_exp (cv.Num 2) (cv.Num 3)))
                                     (cv.Num 2))
                                   (cv_exp (cv.Num 2) (cv.Num 1)))
                                 (cv.Num 0))))
                           (cv_APPEND
                             (cv.Pair
                               (cv_add
                                 (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                                 (cv_add
                                   (cv_mul
                                     (cv_mod
                                       (cv_div
                                         (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                         (cv_exp (cv.Num 2) (cv.Num 0)))
                                       (cv.Num 8))
                                     (cv_exp (cv.Num 2) (cv.Num 3)))
                                   (cv.Num 4)))
                               (cv.Pair
                                 (cv_add
                                   (cv_mul (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))) (cv_exp (cv.Num 2) (cv.Num 6)))
                                   (cv_add
                                     (cv_mul
                                       (cv_mod
                                         (cv_div
                                           (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                           (cv_exp (cv.Num 2) (cv.Num 0)))
                                         (cv.Num 8))
                                       (cv_exp (cv.Num 2) (cv.Num 3)))
                                     (cv.Num 5)))
                                 (cv.Num 0)))
                             (cv.Pair (cv_fst cv2) (cv_snd cv2)))))
                       (cv.Num 0))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 16)
                 let cv2 := cv_mod
                     (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 0)))
                     (cv.Num 8)
                 let cv3 := cv_if
                     (cv_if
                       (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 0))
                       (cv_sub (cv.Num 1) (cv_eq cv2 (cv.Num 5)))
                       (cv.Num 0))
                     (cv.Pair (cv.Num 0) (cv.Num 0))
                     (cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 cv_if
                   (cv_ispair cv3)
                   (cv_if
                     (cv_if
                       (cv_eq (cv_fst cv3) (cv.Num 0))
                       (cv.Num 1)
                       (cv_if (cv_eq (cv_fst cv3) (cv.Num 1)) (cv.Num 1) (cv_eq (cv_fst cv3) (cv.Num 4))))
                     (cv.Pair
                       (cv.Num 1)
                       (cv.Pair
                         (cv_add
                           (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
                           (cv_add
                             (cv_mul
                               (cv_mod
                                 (cv_div
                                   (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                   (cv_exp (cv.Num 2) (cv.Num 3)))
                                 (cv.Num 2))
                               (cv_exp (cv.Num 2) (cv.Num 2)))
                             (cv_add
                               (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 1)))
                               (cv_mod
                                 (cv_div
                                   (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                   (cv_exp (cv.Num 2) (cv.Num 3)))
                                 (cv.Num 2)))))
                         (cv_APPEND
                           (cv.Pair
                             (cv_add
                               (cv_mul
                                 (cv_if
                                   (cv_sub (cv_fst cv3) (cv.Num 0))
                                   (cv_if (cv_eq (cv_fst cv3) (cv.Num 1)) (cv.Num 1) (cv.Num 2))
                                   (cv.Num 0))
                                 (cv_exp (cv.Num 2) (cv.Num 6)))
                               (cv_add
                                 (cv_mul
                                   (cv_mod
                                     (cv_div
                                       (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                       (cv_exp (cv.Num 2) (cv.Num 0)))
                                     (cv.Num 8))
                                   (cv_exp (cv.Num 2) (cv.Num 3)))
                                 cv2))
                             (cv_if
                               (cv_eq cv2 (cv.Num 4))
                               (cv.Pair (cv_add (cv_mul (cv.Num 4) (cv_exp (cv.Num 2) (cv.Num 3))) cv2) (cv.Num 0))
                               (cv.Num 0)))
                           (cv_snd cv3))))
                     (cv.Num 0))
                   (cv.Num 0))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv.Pair
                    (cv.Num 1)
                    (cv.Pair
                      (cv_add
                        (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
                        (cv_add
                          (cv_mul
                            (cv_mod
                              (cv_div
                                (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                (cv_exp (cv.Num 2) (cv.Num 3)))
                              (cv.Num 2))
                            (cv_exp (cv.Num 2) (cv.Num 2)))
                          (cv.Num 0)))
                      (cv.Pair
                        (cv_add
                          (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                          (cv_add
                            (cv_mul
                              (cv_mod
                                (cv_div
                                  (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                  (cv_exp (cv.Num 2) (cv.Num 0)))
                                (cv.Num 8))
                              (cv_exp (cv.Num 2) (cv.Num 3)))
                            (cv.Num 5)))
                        (cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                  (let cv1 := cv_e_imm32 (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                   cv_if
                     (cv_ispair cv1)
                     (cv.Pair
                       (cv.Num 1)
                       (cv.Pair
                         (cv_add
                           (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 3)))
                           (cv_add
                             (cv_mul
                               (cv_mod
                                 (cv_div
                                   (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 4) (cv.Num 4))))
                                   (cv_exp (cv.Num 2) (cv.Num 3)))
                                 (cv.Num 2))
                               (cv_exp (cv.Num 2) (cv.Num 2)))
                             (cv.Num 0)))
                         (cv_APPEND
                           (cv.Pair
                             (cv_add
                               (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                               (cv_add
                                 (cv_mul
                                   (cv_mod
                                     (cv_div
                                       (cv_mod (cv_fst cv_v) (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                       (cv_exp (cv.Num 2) (cv.Num 0)))
                                     (cv.Num 8))
                                   (cv_exp (cv.Num 2) (cv.Num 3)))
                                 (cv.Num 4)))
                             (cv.Pair (cv.Num 37) (cv.Num 0)))
                           (cv.Pair (cv_fst cv1) (cv_snd cv1)))))
                     (cv.Num 0)))))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: cv_e_opc cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (let
        cv0 = cv_e_ModRM (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0)) (cv_APPEND (cv_rex_prefix (cv_fst (cv_snd cv0))) (cv$Pair (cv_fst cv_v) (cv_snd (cv_snd cv0)))) (cv$Num 0))
          (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_opc (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (let cv1 := cv_e_ModRM (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
       cv_if
         (cv_ispair cv1)
         (cv_if
           (cv_ispair (cv_snd cv1))
           (cv_APPEND (cv_rex_prefix (cv_fst (cv_snd cv1))) (cv.Pair (cv_fst cv_v) (cv_snd (cv_snd cv1))))
           (cv.Num 0))
         (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_znop cv_n =
cv_if (cv_eq cv_n (cv$Num 1)) (cv$Pair (cv$Num 144) (cv$Num 0))
  (cv_if (cv_eq cv_n (cv$Num 2)) (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 144) (cv$Num 0)))
     (cv_if (cv_eq cv_n (cv$Num 3)) (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 0) (cv$Num 0))))
        (cv_if (cv_eq cv_n (cv$Num 4)) (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 0) (cv$Num 0)))))
           (cv_if (cv_eq cv_n (cv$Num 5))
              (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))
              (cv_if (cv_eq cv_n (cv$Num 6))
                 (cv$Pair (cv$Num 102)
                    (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 31) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))))
                 (cv_if (cv_eq cv_n (cv$Num 7))
                    (cv$Pair (cv$Num 15)
                       (cv$Pair (cv$Num 31)
                          (cv$Pair (cv$Num 128) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))))
                    (cv_if (cv_eq cv_n (cv$Num 8))
                       (cv$Pair (cv$Num 15)
                          (cv$Pair (cv$Num 31)
                             (cv$Pair (cv$Num 132)
                                (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))))))))
                       (cv_if (cv_eq cv_n (cv$Num 9))
                          (cv$Pair (cv$Num 102)
                             (cv$Pair (cv$Num 15)
                                (cv$Pair (cv$Num 31)
                                   (cv$Pair (cv$Num 132)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))))))))))
                          (cv$Num 0))))))))) -/
def cv_znop (cv_n : cv) : cv :=
  cv_if
    (cv_eq cv_n (cv.Num 1))
    (cv.Pair (cv.Num 144) (cv.Num 0))
    (cv_if
      (cv_eq cv_n (cv.Num 2))
      (cv.Pair (cv.Num 102) (cv.Pair (cv.Num 144) (cv.Num 0)))
      (cv_if
        (cv_eq cv_n (cv.Num 3))
        (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 0) (cv.Num 0))))
        (cv_if
          (cv_eq cv_n (cv.Num 4))
          (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 0) (cv.Num 0)))))
          (cv_if
            (cv_eq cv_n (cv.Num 5))
            (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))
            (cv_if
              (cv_eq cv_n (cv.Num 6))
              (cv.Pair
                (cv.Num 102)
                (cv.Pair
                  (cv.Num 15)
                  (cv.Pair (cv.Num 31) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))))
              (cv_if
                (cv_eq cv_n (cv.Num 7))
                (cv.Pair
                  (cv.Num 15)
                  (cv.Pair
                    (cv.Num 31)
                    (cv.Pair
                      (cv.Num 128)
                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))))
                (cv_if
                  (cv_eq cv_n (cv.Num 8))
                  (cv.Pair
                    (cv.Num 15)
                    (cv.Pair
                      (cv.Num 31)
                      (cv.Pair
                        (cv.Num 132)
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))))))))
                  (cv_if
                    (cv_eq cv_n (cv.Num 9))
                    (cv.Pair
                      (cv.Num 102)
                      (cv.Pair
                        (cv.Num 15)
                        (cv.Pair
                          (cv.Num 31)
                          (cv.Pair
                            (cv.Num 132)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))))))))))
                    (cv.Num 0)))))))))

/- HOL4: cv_Zsize_width cv_size =
cv_if (cv_ispair cv_size) (cv$Num 8) (cv_if (cv_lt (cv$Num 0) cv_size) (cv_if (cv_lt (cv$Num 1) cv_size) (cv$Num 64) (cv$Num 32)) (cv$Num 16)) -/
def cv_Zsize_width (cv_size : cv) : cv :=
  cv_if
    (cv_ispair cv_size)
    (cv.Num 8)
    (cv_if (cv_lt (cv.Num 0) cv_size) (cv_if (cv_lt (cv.Num 1) cv_size) (cv.Num 64) (cv.Num 32)) (cv.Num 16))

/- HOL4: cv_e_imm64 cv_imm =
cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 8) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 256))
  (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 16) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 8))) (cv$Num 256))
     (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 24) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 16))) (cv$Num 256))
        (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 32) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 24))) (cv$Num 256))
           (cv$Pair
              (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 40) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 32))) (cv$Num 256))
              (cv$Pair
                 (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 48) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 40))) (cv$Num 256))
                 (cv$Pair
                    (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 56) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 48))) (cv$Num 256))
                    (cv$Pair
                       (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 64) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 56)))
                          (cv$Num 256)) (cv$Num 0)))))))) -/
def cv_e_imm64 (cv_imm : cv) : cv :=
  cv.Pair
    (cv_mod
      (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 8) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 0)))
      (cv.Num 256))
    (cv.Pair
      (cv_mod
        (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 16) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 8)))
        (cv.Num 256))
      (cv.Pair
        (cv_mod
          (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 24) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 16)))
          (cv.Num 256))
        (cv.Pair
          (cv_mod
            (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 32) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 24)))
            (cv.Num 256))
          (cv.Pair
            (cv_mod
              (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 40) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 32)))
              (cv.Num 256))
            (cv.Pair
              (cv_mod
                (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 48) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 40)))
                (cv.Num 256))
              (cv.Pair
                (cv_mod
                  (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 56) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 48)))
                  (cv.Num 256))
                (cv.Pair
                  (cv_mod
                    (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 64) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 56)))
                    (cv.Num 256))
                  (cv.Num 0))))))))

/- HOL4: cv_e_imm16 cv_imm =
cv_if
  (cv_if (cv_sub (cv$Num 1) (cv_word_lt cv_imm (cv$Num 18446744073709518848) (cv_div cv_imm (cv$Num 9223372036854775808)) (cv$Num 1)))
     (cv_sub (cv$Num 1) (cv_word_lt (cv$Num 32767) cv_imm (cv$Num 0) (cv_div cv_imm (cv$Num 9223372036854775808)))) (cv$Num 0))
  (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 8) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 256))
     (cv$Pair (cv_mod (cv_div (cv_mod cv_imm (cv_exp (cv$Num 2) (cv_min (cv$Num 16) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 8))) (cv$Num 256))
        (cv$Num 0))) (cv$Num 0) -/
def cv_e_imm16 (cv_imm : cv) : cv :=
  cv_if
    (cv_if
      (cv_sub
        (cv.Num 1)
        (cv_prim.cv_word_lt cv_imm (cv.Num 18446744073709518848) (cv_div cv_imm (cv.Num 9223372036854775808)) (cv.Num 1)))
      (cv_sub (cv.Num 1) (cv_prim.cv_word_lt (cv.Num 32767) cv_imm (cv.Num 0) (cv_div cv_imm (cv.Num 9223372036854775808))))
      (cv.Num 0))
    (cv.Pair
      (cv_mod
        (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 8) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 0)))
        (cv.Num 256))
      (cv.Pair
        (cv_mod
          (cv_div (cv_mod cv_imm (cv_exp (cv.Num 2) (cv_min (cv.Num 16) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 8)))
          (cv.Num 256))
        (cv.Num 0)))
    (cv.Num 0)

/- HOL4: cv_e_opsize cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_fst cv_v))
     (let
        cv0 = cv_rex_prefix (cv_snd cv_v)
      in
        cv$Pair (cv_if (cv_if (cv_snd (cv_fst cv_v)) (cv_eq cv0 (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 64) (cv$Num 0)) cv0) (cv$Num 0))
     (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv_rex_prefix (cv_word_or (cv_snd cv_v) (cv$Num 8))) (cv$Num 1))
           (cv$Pair (cv_rex_prefix (cv_word_and (cv_snd cv_v) (cv$Num 7))) (cv$Num 1)))
        (cv$Pair (cv_APPEND (cv$Pair (cv$Num 102) (cv$Num 0)) (cv_rex_prefix (cv_word_and (cv_snd cv_v) (cv$Num 7)))) (cv$Num 1)))) (cv$Num 0) -/
def cv_e_opsize (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_fst cv_v))
      (let cv1 := cv_rex_prefix (cv_snd cv_v)
       cv.Pair
         (cv_if (cv_if (cv_snd (cv_fst cv_v)) (cv_eq cv1 (cv.Num 0)) (cv.Num 0)) (cv.Pair (cv.Num 64) (cv.Num 0)) cv1)
         (cv.Num 0))
      (cv_if
        (cv_lt (cv.Num 0) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 1) (cv_fst cv_v))
          (cv.Pair (cv_rex_prefix (cv_word_or (cv_snd cv_v) (cv.Num 8))) (cv.Num 1))
          (cv.Pair (cv_rex_prefix (cv_word_and (cv_snd cv_v) (cv.Num 7))) (cv.Num 1)))
        (cv.Pair (cv_APPEND (cv.Pair (cv.Num 102) (cv.Num 0)) (cv_rex_prefix (cv_word_and (cv_snd cv_v) (cv.Num 7)))) (cv.Num 1))))
    (cv.Num 0)

/- HOL4: cv_e_opsize_imm cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (let
           cv0 = cv_e_opsize (cv$Pair (cv_fst cv_v) (cv_fst (cv_snd cv_v)))
         in
           cv_if (cv_ispair cv0)
             (let
                cv1 = cv_if (cv_if (cv_eq (cv_fst cv_v) (cv$Num 2)) (cv_snd (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 1) (cv_fst cv_v)
              in
                cv_if (cv_ispair cv1)
                  (let
                     cv2 = cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
                   in
                     cv_if (cv_ispair cv2)
                       (cv_if (cv_eq (cv_snd cv0) (cv$Num 0))
                          (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_snd cv0) (cv$Pair (cv_fst cv2) (cv_snd cv2))))) (cv$Num 0))
                       (cv$Num 0))
                  (cv_if (cv_lt (cv$Num 0) cv1)
                     (cv_if (cv_lt (cv$Num 1) cv1)
                        (cv_if (cv_eq (cv_snd cv0) (cv$Num 1))
                           (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_snd cv0) (cv_e_imm64 (cv_fst (cv_snd (cv_snd cv_v))))))) (cv$Num 0))
                        (let
                           cv2 = cv_e_imm32 (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv2)
                             (cv_if (cv_eq (cv_snd cv0) (cv$Num 1))
                                (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_snd cv0) (cv$Pair (cv_fst cv2) (cv_snd cv2))))) (cv$Num 0))
                             (cv$Num 0)))
                     (let
                        cv2 = cv_e_imm16 (cv_fst (cv_snd (cv_snd cv_v)))
                      in
                        cv_if (cv_ispair cv2)
                          (cv_if (cv_eq (cv_snd cv0) (cv$Num 1))
                             (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv0) (cv$Pair (cv_snd cv0) (cv$Pair (cv_fst cv2) (cv_snd cv2))))) (cv$Num 0))
                          (cv$Num 0)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_opsize_imm (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv_v)))
        (let cv1 := cv_e_opsize (cv.Pair (cv_fst cv_v) (cv_fst (cv_snd cv_v)))
         cv_if
           (cv_ispair cv1)
           (let cv2 := cv_if (cv_if (cv_eq (cv_fst cv_v) (cv.Num 2)) (cv_snd (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 1) (cv_fst cv_v)
            cv_if
              (cv_ispair cv2)
              (let cv3 := cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
               cv_if
                 (cv_ispair cv3)
                 (cv_if
                   (cv_eq (cv_snd cv1) (cv.Num 0))
                   (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv.Pair (cv_fst cv3) (cv_snd cv3)))))
                   (cv.Num 0))
                 (cv.Num 0))
              (cv_if
                (cv_lt (cv.Num 0) cv2)
                (cv_if
                  (cv_lt (cv.Num 1) cv2)
                  (cv_if
                    (cv_eq (cv_snd cv1) (cv.Num 1))
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv_e_imm64 (cv_fst (cv_snd (cv_snd cv_v)))))))
                    (cv.Num 0))
                  (let cv3 := cv_e_imm32 (cv_fst (cv_snd (cv_snd cv_v)))
                   cv_if
                     (cv_ispair cv3)
                     (cv_if
                       (cv_eq (cv_snd cv1) (cv.Num 1))
                       (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv.Pair (cv_fst cv3) (cv_snd cv3)))))
                       (cv.Num 0))
                     (cv.Num 0)))
                (let cv3 := cv_e_imm16 (cv_fst (cv_snd (cv_snd cv_v)))
                 cv_if
                   (cv_ispair cv3)
                   (cv_if
                     (cv_eq (cv_snd cv1) (cv.Num 1))
                     (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv1) (cv.Pair (cv_snd cv1) (cv.Pair (cv_fst cv3) (cv_snd cv3)))))
                     (cv.Num 0))
                   (cv.Num 0))))
           (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_e_rm_imm cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
           (let
              cv0 = cv_e_ModRM (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
            in
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                   (let
                      cv1 =
                        cv_e_opsize_imm (cv$Pair (cv_fst cv_v) (cv$Pair (cv_fst (cv_snd cv0)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 1))))
                    in
                      cv_if (cv_ispair cv1)
                        (cv_if (cv_ispair (cv_snd cv1))
                           (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                              (cv_APPEND (cv_fst (cv_snd cv1))
                                 (cv_APPEND (cv$Pair (cv_word_or (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv1)))) (cv$Num 0))
                                    (cv_APPEND (cv_snd (cv_snd cv0)) (cv_snd (cv_snd (cv_snd cv1)))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_rm_imm (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if
          (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (let cv1 := cv_e_ModRM (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
           cv_if
             (cv_ispair cv1)
             (cv_if
               (cv_ispair (cv_snd cv1))
               (let cv2 := cv_e_opsize_imm
                   (cv.Pair (cv_fst cv_v) (cv.Pair (cv_fst (cv_snd cv1)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 1))))
                cv_if
                  (cv_ispair cv2)
                  (cv_if
                    (cv_ispair (cv_snd cv2))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd cv2)))
                      (cv_APPEND
                        (cv_fst (cv_snd cv2))
                        (cv_APPEND
                          (cv.Pair
                            (cv_word_or (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd cv2))))
                            (cv.Num 0))
                          (cv_APPEND (cv_snd (cv_snd cv1)) (cv_snd (cv_snd (cv_snd cv2))))))
                      (cv.Num 0))
                    (cv.Num 0))
                  (cv.Num 0))
               (cv.Num 0))
             (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_Zbit_test_name2num cv_v =
cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)) -/
def cv_Zbit_test_name2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))

/- HOL4: cv_e_rm_imm8b cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
           (let
              cv0 = cv_e_ModRM (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
            in
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                   (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                      (let
                         cv1 = cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
                       in
                         cv_if (cv_ispair cv1)
                           (cv_APPEND (cv_fst (cv_e_opsize (cv$Pair (cv_fst cv_v) (cv_fst (cv_snd cv0)))))
                              (cv_APPEND (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_APPEND (cv$Pair (cv_word_or (cv_fst (cv_snd (cv_snd cv0))) (cv$Num 32)) (cv$Num 0))
                                    (cv_APPEND (cv_snd (cv_snd (cv_snd cv0))) (cv$Pair (cv_fst cv1) (cv_snd cv1)))))) (cv$Num 0)) (cv$Num 0))
                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_rm_imm8b (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if
          (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (let cv1 := cv_e_ModRM (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
           cv_if
             (cv_ispair cv1)
             (cv_if
               (cv_ispair (cv_snd cv1))
               (cv_if
                 (cv_ispair (cv_snd (cv_snd cv1)))
                 (let cv2 := cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
                  cv_if
                    (cv_ispair cv2)
                    (cv_APPEND
                      (cv_fst (cv_e_opsize (cv.Pair (cv_fst cv_v) (cv_fst (cv_snd cv1)))))
                      (cv_APPEND
                        (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_APPEND
                          (cv.Pair (cv_word_or (cv_fst (cv_snd (cv_snd cv1))) (cv.Num 32)) (cv.Num 0))
                          (cv_APPEND (cv_snd (cv_snd (cv_snd cv1))) (cv.Pair (cv_fst cv2) (cv_snd cv2))))))
                    (cv.Num 0))
                 (cv.Num 0))
               (cv.Num 0))
             (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_Zbinop_name2num cv_v =
cv_if (cv_lt (cv$Num 7) cv_v)
  (cv_if (cv_lt (cv$Num 11) cv_v)
     (cv_if (cv_lt (cv$Num 13) cv_v) (cv_if (cv_lt (cv$Num 14) cv_v) (cv$Num 15) (cv$Num 14)) (cv_if (cv_lt (cv$Num 12) cv_v) (cv$Num 13) (cv$Num 12)))
     (cv_if (cv_lt (cv$Num 9) cv_v) (cv_if (cv_lt (cv$Num 10) cv_v) (cv$Num 11) (cv$Num 10)) (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Num 9) (cv$Num 8))))
  (cv_if (cv_lt (cv$Num 3) cv_v)
     (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 7) (cv$Num 6)) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 5) (cv$Num 4)))
     (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)))) -/
def cv_Zbinop_name2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 7) cv_v)
    (cv_if
      (cv_lt (cv.Num 11) cv_v)
      (cv_if
        (cv_lt (cv.Num 13) cv_v)
        (cv_if (cv_lt (cv.Num 14) cv_v) (cv.Num 15) (cv.Num 14))
        (cv_if (cv_lt (cv.Num 12) cv_v) (cv.Num 13) (cv.Num 12)))
      (cv_if
        (cv_lt (cv.Num 9) cv_v)
        (cv_if (cv_lt (cv.Num 10) cv_v) (cv.Num 11) (cv.Num 10))
        (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Num 9) (cv.Num 8))))
    (cv_if
      (cv_lt (cv.Num 3) cv_v)
      (cv_if
        (cv_lt (cv.Num 5) cv_v)
        (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 7) (cv.Num 6))
        (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 5) (cv.Num 4)))
      (cv_if
        (cv_lt (cv.Num 1) cv_v)
        (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
        (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))))

/- HOL4: cv_e_rax_imm cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (let
        cv0 = cv_e_opsize_imm (cv$Pair (cv_fst cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Num 1))))
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
             (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                (cv_APPEND (cv_fst (cv_snd cv0))
                   (cv_APPEND (cv$Pair (cv_word_or (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv0)))) (cv$Num 0)) (cv_snd (cv_snd (cv_snd cv0)))))
                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_rax_imm (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (let cv1 := cv_e_opsize_imm (cv.Pair (cv_fst cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Num 1))))
       cv_if
         (cv_ispair cv1)
         (cv_if
           (cv_ispair (cv_snd cv1))
           (cv_if
             (cv_ispair (cv_snd (cv_snd cv1)))
             (cv_APPEND
               (cv_fst (cv_snd cv1))
               (cv_APPEND
                 (cv.Pair (cv_word_or (cv_snd (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv1)))) (cv.Num 0))
                 (cv_snd (cv_snd (cv_snd cv1)))))
             (cv.Num 0))
           (cv.Num 0))
         (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_e_rm_imm8 cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
           (let
              cv0 = cv_e_ModRM (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
            in
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                   (let
                      cv1 = cv_e_opsize (cv$Pair (cv_fst cv_v) (cv_fst (cv_snd cv0)))
                    in
                      cv_if (cv_ispair cv1)
                        (let
                           cv2 = cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
                         in
                           cv_if (cv_ispair cv2)
                             (cv_APPEND (cv_fst cv1)
                                (cv_APPEND (cv$Pair (cv_word_or (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv1)) (cv$Num 0))
                                   (cv_APPEND (cv_snd (cv_snd cv0)) (cv$Pair (cv_fst cv2) (cv_snd cv2))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_e_rm_imm8 (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if
          (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (let cv1 := cv_e_ModRM (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd cv_v)))
           cv_if
             (cv_ispair cv1)
             (cv_if
               (cv_ispair (cv_snd cv1))
               (let cv2 := cv_e_opsize (cv.Pair (cv_fst cv_v) (cv_fst (cv_snd cv1)))
                cv_if
                  (cv_ispair cv2)
                  (let cv3 := cv_e_imm8 (cv_fst (cv_snd (cv_snd cv_v)))
                   cv_if
                     (cv_ispair cv3)
                     (cv_APPEND
                       (cv_fst cv2)
                       (cv_APPEND
                         (cv.Pair (cv_word_or (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd cv2)) (cv.Num 0))
                         (cv_APPEND (cv_snd (cv_snd cv1)) (cv.Pair (cv_fst cv3) (cv_snd cv3)))))
                     (cv.Num 0))
                  (cv.Num 0))
               (cv.Num 0))
             (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_e_gen_rm_reg cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v))
     (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (let
                 cv0 = cv_e_ModRM (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
               in
                 cv_if (cv_ispair cv0)
                   (cv_if (cv_ispair (cv_snd cv0))
                      (let
                         cv1 = cv_e_opsize (cv$Pair (cv_fst cv_v) (cv_fst (cv_snd cv0)))
                       in
                         cv_if (cv_ispair cv1)
                           (cv_APPEND (cv_fst cv1)
                              (cv_APPEND (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                 (cv_APPEND
                                    (cv$Pair
                                       (cv_word_or (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv_snd cv1))) (cv$Num 0))
                                    (cv_snd (cv_snd cv0))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
  (cv$Num 0) -/
def cv_e_gen_rm_reg (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv_v)))
        (cv_if
          (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
          (cv_if
            (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
            (let cv1 := cv_e_ModRM (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd cv_v)))
             cv_if
               (cv_ispair cv1)
               (cv_if
                 (cv_ispair (cv_snd cv1))
                 (let cv2 := cv_e_opsize (cv.Pair (cv_fst cv_v) (cv_fst (cv_snd cv1)))
                  cv_if
                    (cv_ispair cv2)
                    (cv_APPEND
                      (cv_fst cv2)
                      (cv_APPEND
                        (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        (cv_APPEND
                          (cv.Pair
                            (cv_word_or
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv_if
                                (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_snd cv2)))
                            (cv.Num 0))
                          (cv_snd (cv_snd cv1)))))
                    (cv.Num 0))
                 (cv.Num 0))
               (cv.Num 0))
            (cv.Num 0))
          (cv.Num 0))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_total_num2Zreg cv_n =
cv_if (cv_eq cv_n (cv$Num 1)) (cv$Num 1)
  (cv_if (cv_eq cv_n (cv$Num 2)) (cv$Num 2)
     (cv_if (cv_eq cv_n (cv$Num 3)) (cv$Num 3)
        (cv_if (cv_eq cv_n (cv$Num 4)) (cv$Num 4)
           (cv_if (cv_eq cv_n (cv$Num 5)) (cv$Num 5)
              (cv_if (cv_eq cv_n (cv$Num 6)) (cv$Num 6)
                 (cv_if (cv_eq cv_n (cv$Num 7)) (cv$Num 7)
                    (cv_if (cv_eq cv_n (cv$Num 8)) (cv$Num 8)
                       (cv_if (cv_eq cv_n (cv$Num 9)) (cv$Num 9)
                          (cv_if (cv_eq cv_n (cv$Num 10)) (cv$Num 10)
                             (cv_if (cv_eq cv_n (cv$Num 11)) (cv$Num 11)
                                (cv_if (cv_eq cv_n (cv$Num 12)) (cv$Num 12)
                                   (cv_if (cv_eq cv_n (cv$Num 13)) (cv$Num 13)
                                      (cv_if (cv_eq cv_n (cv$Num 14)) (cv$Num 14) (cv_if (cv_eq cv_n (cv$Num 15)) (cv$Num 15) (cv$Num 0))))))))))))))) -/
def cv_total_num2Zreg (cv_n : cv) : cv :=
  cv_if
    (cv_eq cv_n (cv.Num 1))
    (cv.Num 1)
    (cv_if
      (cv_eq cv_n (cv.Num 2))
      (cv.Num 2)
      (cv_if
        (cv_eq cv_n (cv.Num 3))
        (cv.Num 3)
        (cv_if
          (cv_eq cv_n (cv.Num 4))
          (cv.Num 4)
          (cv_if
            (cv_eq cv_n (cv.Num 5))
            (cv.Num 5)
            (cv_if
              (cv_eq cv_n (cv.Num 6))
              (cv.Num 6)
              (cv_if
                (cv_eq cv_n (cv.Num 7))
                (cv.Num 7)
                (cv_if
                  (cv_eq cv_n (cv.Num 8))
                  (cv.Num 8)
                  (cv_if
                    (cv_eq cv_n (cv.Num 9))
                    (cv.Num 9)
                    (cv_if
                      (cv_eq cv_n (cv.Num 10))
                      (cv.Num 10)
                      (cv_if
                        (cv_eq cv_n (cv.Num 11))
                        (cv.Num 11)
                        (cv_if
                          (cv_eq cv_n (cv.Num 12))
                          (cv.Num 12)
                          (cv_if
                            (cv_eq cv_n (cv.Num 13))
                            (cv.Num 13)
                            (cv_if (cv_eq cv_n (cv.Num 14)) (cv.Num 14) (cv_if (cv_eq cv_n (cv.Num 15)) (cv.Num 15) (cv.Num 0)))))))))))))))

/- HOL4: cv_xmm_mem_to_rm cv_x =
cv_if (cv_lt (cv$Num 0) (cv_fst cv_x)) (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd cv_x)))
  (cv_if (cv_ispair cv_x) (cv$Pair (cv$Num 0) (cv_snd cv_x)) (cv$Num 0)) -/
def cv_xmm_mem_to_rm (cv_x : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 0) (cv_fst cv_x))
    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_snd cv_x)))
    (cv_if (cv_ispair cv_x) (cv.Pair (cv.Num 0) (cv_snd cv_x)) (cv.Num 0))

/- HOL4: cv_sse_logic2num cv_v =
cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)) -/
def cv_sse_logic2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))

/- HOL4: cv_encode_sse_binop cv_bop =
cv_if (cv_lt (cv$Num 2) cv_bop) (cv_if (cv_lt (cv$Num 3) cv_bop) (cv_if (cv_lt (cv$Num 4) cv_bop) (cv$Num 5) (cv$Num 7)) (cv$Num 6))
  (cv_if (cv_lt (cv$Num 0) cv_bop) (cv_if (cv_lt (cv$Num 1) cv_bop) (cv$Num 1) (cv$Num 4)) (cv$Num 0)) -/
def cv_encode_sse_binop (cv_bop : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 2) cv_bop)
    (cv_if (cv_lt (cv.Num 3) cv_bop) (cv_if (cv_lt (cv.Num 4) cv_bop) (cv.Num 5) (cv.Num 7)) (cv.Num 6))
    (cv_if (cv_lt (cv.Num 0) cv_bop) (cv_if (cv_lt (cv.Num 1) cv_bop) (cv.Num 1) (cv.Num 4)) (cv.Num 0))

/- HOL4: cv_sse_compare2num cv_v =
cv_if (cv_lt (cv$Num 3) cv_v)
  (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 7) (cv$Num 6)) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 5) (cv$Num 4)))
  (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0))) -/
def cv_sse_compare2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 3) cv_v)
    (cv_if
      (cv_lt (cv.Num 5) cv_v)
      (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 7) (cv.Num 6))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 5) (cv.Num 4)))
    (cv_if
      (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0)))

/- HOL4: cv_encode_sse cv_i =
cv_if (cv_lt (cv$Num 21) (cv_fst cv_i))
  (cv_if (cv_lt (cv$Num 32) (cv_fst cv_i))
     (cv_if (cv_lt (cv$Num 38) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 41) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 42) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 43) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                      (cv$Pair
                                         (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                            (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 2)))
                                               (cv_mod (cv_sse_logic2num (cv_fst (cv_snd cv_i))) (cv$Num 4)))) (cv$Pair (cv$Num 1) (cv$Num 0))))))))
                       (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                         (cv$Pair
                                            (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                               (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 2)))
                                                  (cv_mod (cv_sse_logic2num (cv_fst (cv_snd cv_i))) (cv$Num 4)))) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv$Pair (cv$Num 243)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                      (cv$Pair
                                         (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                            (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 3))) (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                                         (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 39) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 40) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv$Pair (cv$Num 242)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                         (cv$Pair
                                            (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                               (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 3))) (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                                            (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                      (cv$Pair
                                         (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                            (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 3))) (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                                         (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                      (cv$Pair
                                         (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 4)))
                                            (cv_add (cv_mul (cv$Num 1) (cv_exp (cv$Num 2) (cv$Num 3))) (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                                         (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 35) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 36) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 37) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 243)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 81) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 242)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 81) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_e_gen_rm_reg
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                          (cv$Pair (cv_fst (cv_snd cv_i))
                             (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 81) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 33) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 34) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 81) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_APPEND
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                (cv$Pair (cv$Num 2) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                    (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))))
     (cv_if (cv_lt (cv$Num 26) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 29) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 30) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 31) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_APPEND
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                (cv$Pair (cv$Num 4) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                    (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 27) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 28) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 6)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 113) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_APPEND
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                    (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 23) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 24) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 25) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 6)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_APPEND
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                                   (cv$Pair (cv$Num 7)
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Num 0))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv$Pair (cv$Num 102)
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                             (cv$Pair (cv_fst (cv_snd cv_i))
                                (cv$Pair (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 56) (cv$Num 0))) (cv$Pair (cv$Num 41) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                 (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 22) (cv_fst cv_i))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                       (cv$Pair (cv$Num 102)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv$Num 2) (cv$Num 1))
                                (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                         (cv$Pair
                                            (cv_add (cv_mul (cv$Num 3) (cv_exp (cv$Num 2) (cv$Num 5)))
                                               (cv_add
                                                  (cv_mul
                                                     (cv_mod
                                                        (cv_v2n_custom (cv$Num 0) (cv$Pair (cv_sub (cv$Num 1) (cv_fst (cv_snd cv_i))) (cv$Num 0)))
                                                        (cv$Num 2)) (cv_exp (cv$Num 2) (cv$Num 4))) (cv$Num 14))) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                       (cv_APPEND (cv_if (cv_fst (cv_snd cv_i)) (cv$Pair (cv$Num 102) (cv$Num 0)) (cv$Num 0))
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                             (cv_APPEND (cv_if (cv_fst (cv_snd cv_i)) (cv$Pair (cv$Num 102) (cv$Num 0)) (cv$Num 0))
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_xmm_mem_to_rm (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 17) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                             (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))))))
  (cv_if (cv_lt (cv$Num 10) (cv_fst cv_i))
     (cv_if (cv_lt (cv$Num 15) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 18) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 19) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 20) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                       (cv$Pair (cv$Num 243)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_snd (cv_fst (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv_if (cv_ispair (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                             (cv$Pair (cv$Num 243)
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_xmm_mem_to_rm (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_i)))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 17) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                             (cv$Num 0)) (cv$Num 0))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                       (cv$Pair (cv$Num 242)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_snd (cv_fst (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 16) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv_if (cv_ispair (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                             (cv$Pair (cv$Num 242)
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_xmm_mem_to_rm (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_i)))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 17) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                             (cv$Num 0)) (cv$Num 0))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                    (cv$Pair (cv$Num 243)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 0))
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_snd (cv_fst (cv_snd cv_i))) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 126) (cv$Num 0))))))))
                    (cv_if (cv_ispair (cv_fst (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                          (cv$Pair (cv$Num 102)
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 0))
                                   (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd cv_i))))
                                      (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 214) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0)))
                 (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 16) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 17) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                          (cv_APPEND (cv_if (cv_fst (cv_snd cv_i)) (cv$Pair (cv$Num 102) (cv$Num 0)) (cv$Num 0))
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 40) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_APPEND (cv_if (cv_fst (cv_snd cv_i)) (cv$Pair (cv$Num 102) (cv$Num 0)) (cv$Num 0))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv_xmm_mem_to_rm (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))))
                                            (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 41) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                                (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv$Pair (cv$Num 243)
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv$Num 2) (cv$Num 1))
                                   (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 16))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                            (cv$Pair (cv$Num 44)
                                               (cv$Pair (cv$Num 1)
                                                  (cv_mod (cv_v2n_custom (cv$Num 0) (cv$Pair (cv_sub (cv$Num 1) (cv_fst (cv_snd cv_i))) (cv$Num 0)))
                                                     (cv$Num 256)))))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv$Pair (cv$Num 243)
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                             (cv$Pair (cv_fst (cv_snd cv_i))
                                (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 90) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 12) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 13) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 14) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv$Pair (cv$Num 243)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv_if (cv_fst (cv_snd cv_i)) (cv$Num 2) (cv$Num 1))
                                (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 42) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                    (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv$Pair (cv$Num 242)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv_if (cv_fst (cv_snd cv_i)) (cv$Num 2) (cv$Num 1))
                                (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 42) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                    (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv$Pair (cv$Num 242)
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                             (cv$Pair (cv_fst (cv_snd cv_i))
                                (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 90) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 11) (cv_fst cv_i))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                       (cv$Pair (cv$Num 242)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv$Num 2) (cv$Num 1))
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                   (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 16))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                         (cv$Pair (cv$Num 44)
                                            (cv$Pair (cv$Num 1)
                                               (cv_mod (cv_v2n_custom (cv$Num 0) (cv$Pair (cv_sub (cv$Num 1) (cv_fst (cv_snd cv_i))) (cv$Num 0)))
                                                  (cv$Num 256)))))))))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_e_gen_rm_reg
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                          (cv$Pair (cv_fst (cv_snd cv_i))
                             (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 90) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)))))
     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 7) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 8) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 9) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv$Pair (cv_if (cv_fst (cv_snd cv_i)) (cv$Num 243) (cv$Num 102))
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 91) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                    (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 90) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv$Pair (cv_if (cv_fst (cv_snd cv_i)) (cv$Num 102) (cv$Num 242))
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 230) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                 (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 5) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 6) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv$Num 1)
                          (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                             (cv$Pair (cv_fst (cv_snd cv_i))
                                (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 91) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 243)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 230) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_e_gen_rm_reg
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                          (cv$Pair (cv_fst (cv_snd cv_i)) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 47) (cv$Num 0))))))) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 1) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 2) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 3) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv$Pair (cv$Num 102)
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_fst (cv_snd cv_i))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 47) (cv$Pair (cv$Num 1) (cv$Num 0))))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_APPEND
                          (cv$Pair (cv$Num 243)
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 194) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                          (cv$Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv$Num 256)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_APPEND
                       (cv$Pair (cv$Num 242)
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 194) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                       (cv$Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv$Num 256)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 0) (cv_fst cv_i))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_APPEND
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv$Num 1)
                             (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 194) (cv$Pair (cv$Num 1) (cv$Num 0))))))))
                       (cv$Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv$Num 256)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair cv_i)
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_APPEND
                          (cv$Pair (cv$Num 102)
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 194) (cv$Pair (cv$Num 1) (cv$Num 0)))))))))
                          (cv$Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv$Num 256)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))))) -/
def cv_encode_sse (cv_i : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 21) (cv_fst cv_i))
    (cv_if
      (cv_lt (cv.Num 32) (cv_fst cv_i))
      (cv_if
        (cv_lt (cv.Num 38) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 41) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 42) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 43) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv.Pair (cv.Num 15) (cv.Num 0))
                            (cv.Pair
                              (cv_add
                                (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                (cv_add
                                  (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 2)))
                                  (cv_mod (cv_sse_logic2num (cv_fst (cv_snd cv_i))) (cv.Num 4))))
                              (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair
                              (cv.Pair (cv.Num 15) (cv.Num 0))
                              (cv.Pair
                                (cv_add
                                  (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                  (cv_add
                                    (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 2)))
                                    (cv_mod (cv_sse_logic2num (cv_fst (cv_snd cv_i))) (cv.Num 4))))
                                (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv.Pair
                  (cv.Num 243)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv.Pair (cv.Num 15) (cv.Num 0))
                            (cv.Pair
                              (cv_add
                                (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                (cv_add
                                  (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 3)))
                                  (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                              (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 39) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 40) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv.Pair
                    (cv.Num 242)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair
                              (cv.Pair (cv.Num 15) (cv.Num 0))
                              (cv.Pair
                                (cv_add
                                  (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                  (cv_add
                                    (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 3)))
                                    (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                                (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv.Pair (cv.Num 15) (cv.Num 0))
                            (cv.Pair
                              (cv_add
                                (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                (cv_add
                                  (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 3)))
                                  (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                              (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv.Pair (cv.Num 15) (cv.Num 0))
                            (cv.Pair
                              (cv_add
                                (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 4)))
                                (cv_add
                                  (cv_mul (cv.Num 1) (cv_exp (cv.Num 2) (cv.Num 3)))
                                  (cv_encode_sse_binop (cv_fst (cv_snd cv_i)))))
                              (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv.Num 0))))
        (cv_if
          (cv_lt (cv.Num 35) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 36) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 37) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 243)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 81) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 242)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 81) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_e_gen_rm_reg
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                    (cv.Pair
                      (cv_fst (cv_snd cv_i))
                      (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 81) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 33) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 34) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 81) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_APPEND
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                        (cv.Pair
                          (cv.Num 2)
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
              (cv.Num 0)))))
      (cv_if
        (cv_lt (cv.Num 26) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 29) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 30) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 31) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 3)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_APPEND
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                        (cv.Pair
                          (cv.Num 4)
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 27) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 28) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 4)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 6)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 113) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_APPEND
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                        (cv.Pair
                          (cv.Num 6)
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
              (cv.Num 0))))
        (cv_if
          (cv_lt (cv.Num 23) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 24) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 25) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 6)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd cv_i))))
                          (cv.Pair
                            (cv.Num 7)
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Num 0)))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv.Pair
                (cv.Num 102)
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv.Num 1)
                    (cv.Pair
                      (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                      (cv.Pair
                        (cv_fst (cv_snd cv_i))
                        (cv.Pair
                          (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 56) (cv.Num 0)))
                          (cv.Pair (cv.Num 41) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 22) (cv_fst cv_i))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                  (cv.Pair
                    (cv.Num 102)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv.Pair
                              (cv.Pair (cv.Num 15) (cv.Num 0))
                              (cv.Pair
                                (cv_add
                                  (cv_mul (cv.Num 3) (cv_exp (cv.Num 2) (cv.Num 5)))
                                  (cv_add
                                    (cv_mul
                                      (cv_mod
                                        (cv_std.cv_v2n_custom
                                          (cv.Num 0)
                                          (cv.Pair (cv_sub (cv.Num 1) (cv_fst (cv_snd cv_i))) (cv.Num 0)))
                                        (cv.Num 2))
                                      (cv_exp (cv.Num 2) (cv.Num 4)))
                                    (cv.Num 14)))
                                (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                  (cv_APPEND
                    (cv_if (cv_fst (cv_snd cv_i)) (cv.Pair (cv.Num 102) (cv.Num 0)) (cv.Num 0))
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv_APPEND
                        (cv_if (cv_fst (cv_snd cv_i)) (cv.Pair (cv.Num 102) (cv.Num 0)) (cv.Num 0))
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_xmm_mem_to_rm (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 17) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0))))))
    (cv_if
      (cv_lt (cv.Num 10) (cv_fst cv_i))
      (cv_if
        (cv_lt (cv.Num 15) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 18) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 19) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 20) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                  (cv.Pair
                    (cv.Num 243)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_snd (cv_fst (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair
                        (cv.Num 243)
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_xmm_mem_to_rm (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_i)))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 17) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                  (cv.Pair
                    (cv.Num 242)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_snd (cv_fst (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 16) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Pair
                        (cv.Num 242)
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_xmm_mem_to_rm (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_i)))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 17) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_i))))
                (cv.Pair
                  (cv.Num 243)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Pair (cv.Num 3) (cv.Num 0))
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_snd (cv_fst (cv_snd cv_i)))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 126) (cv.Num 0))))))))
                (cv_if
                  (cv_ispair (cv_fst (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv.Pair
                      (cv.Num 102)
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv.Pair (cv.Num 3) (cv.Num 0))
                          (cv.Pair
                            (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd cv_i))))
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd cv_i)))
                              (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 214) (cv.Num 0))))))))
                    (cv.Num 0))
                  (cv.Num 0)))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 16) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 17) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                    (cv_APPEND
                      (cv_if (cv_fst (cv_snd cv_i)) (cv.Pair (cv.Num 102) (cv.Num 0)) (cv.Num 0))
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv.Pair
                              (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 40) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                    (cv_if
                      (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv_if
                        (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_APPEND
                          (cv_if (cv_fst (cv_snd cv_i)) (cv.Pair (cv.Num 102) (cv.Num 0)) (cv.Num 0))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv_xmm_mem_to_rm (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd cv_i))))))
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 41) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                    (cv.Pair
                      (cv.Num 243)
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv.Num 2) (cv.Num 1))
                          (cv.Pair
                            (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                            (cv.Pair
                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 16))
                              (cv.Pair
                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                (cv.Pair
                                  (cv.Num 44)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv_mod
                                      (cv_std.cv_v2n_custom
                                        (cv.Num 0)
                                        (cv.Pair (cv_sub (cv.Num 1) (cv_fst (cv_snd cv_i))) (cv.Num 0)))
                                      (cv.Num 256))))))))))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv.Pair
                (cv.Num 243)
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv.Num 1)
                    (cv.Pair
                      (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                      (cv.Pair
                        (cv_fst (cv_snd cv_i))
                        (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 90) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
              (cv.Num 0))))
        (cv_if
          (cv_lt (cv.Num 12) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 13) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 14) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv.Pair
                    (cv.Num 243)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv_if (cv_fst (cv_snd cv_i)) (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv_snd (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 42) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv.Pair
                    (cv.Num 242)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv_if (cv_fst (cv_snd cv_i)) (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv_snd (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 42) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv.Pair
                (cv.Num 242)
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv.Num 1)
                    (cv.Pair
                      (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                      (cv.Pair
                        (cv_fst (cv_snd cv_i))
                        (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 90) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 11) (cv_fst cv_i))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                  (cv.Pair
                    (cv.Num 242)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv_if (cv_fst (cv_snd (cv_snd cv_i))) (cv.Num 2) (cv.Num 1))
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                          (cv.Pair
                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 16))
                            (cv.Pair
                              (cv.Pair (cv.Num 15) (cv.Num 0))
                              (cv.Pair
                                (cv.Num 44)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_mod
                                    (cv_std.cv_v2n_custom
                                      (cv.Num 0)
                                      (cv.Pair (cv_sub (cv.Num 1) (cv_fst (cv_snd cv_i))) (cv.Num 0)))
                                    (cv.Num 256))))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_e_gen_rm_reg
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                    (cv.Pair
                      (cv_fst (cv_snd cv_i))
                      (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 90) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
              (cv.Num 0)))))
      (cv_if
        (cv_lt (cv.Num 4) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 7) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 8) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 9) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv.Pair
                    (cv_if (cv_fst (cv_snd cv_i)) (cv.Num 243) (cv.Num 102))
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 91) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 90) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv.Pair
                  (cv_if (cv_fst (cv_snd cv_i)) (cv.Num 102) (cv.Num 242))
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 230) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 5) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 6) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv.Num 1)
                    (cv.Pair
                      (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                      (cv.Pair
                        (cv_fst (cv_snd cv_i))
                        (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 91) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 243)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 230) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_e_gen_rm_reg
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                    (cv.Pair (cv_fst (cv_snd cv_i)) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 47) (cv.Num 0)))))))
              (cv.Num 0))))
        (cv_if
          (cv_lt (cv.Num 1) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 2) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 3) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv.Pair
                  (cv.Num 102)
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_fst (cv_snd cv_i))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 47) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_APPEND
                    (cv.Pair
                      (cv.Num 243)
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd cv_i)))
                              (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 194) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                    (cv.Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv.Num 256)) (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_APPEND
                  (cv.Pair
                    (cv.Num 242)
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 194) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                  (cv.Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv.Num 256)) (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst cv_i))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_APPEND
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv.Num 1)
                      (cv.Pair
                        (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 194) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                  (cv.Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv.Num 256)) (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0))
            (cv_if
              (cv_ispair cv_i)
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_APPEND
                    (cv.Pair
                      (cv.Num 102)
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_xmm_mem_to_rm (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd cv_i)))
                              (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 194) (cv.Pair (cv.Num 1) (cv.Num 0)))))))))
                    (cv.Pair (cv_mod (cv_sse_compare2num (cv_fst (cv_snd cv_i))) (cv.Num 256)) (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 0))))))

/- HOL4: cv_Zcond2num cv_v =
cv_if (cv_lt (cv$Num 7) cv_v)
  (cv_if (cv_lt (cv$Num 11) cv_v)
     (cv_if (cv_lt (cv$Num 13) cv_v) (cv_if (cv_lt (cv$Num 14) cv_v) (cv_if (cv_lt (cv$Num 15) cv_v) (cv$Num 16) (cv$Num 15)) (cv$Num 14))
        (cv_if (cv_lt (cv$Num 12) cv_v) (cv$Num 13) (cv$Num 12)))
     (cv_if (cv_lt (cv$Num 9) cv_v) (cv_if (cv_lt (cv$Num 10) cv_v) (cv$Num 11) (cv$Num 10)) (cv_if (cv_lt (cv$Num 8) cv_v) (cv$Num 9) (cv$Num 8))))
  (cv_if (cv_lt (cv$Num 3) cv_v)
     (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 7) (cv$Num 6)) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 5) (cv$Num 4)))
     (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 3) (cv$Num 2)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 1) (cv$Num 0)))) -/
def cv_Zcond2num (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 7) cv_v)
    (cv_if
      (cv_lt (cv.Num 11) cv_v)
      (cv_if
        (cv_lt (cv.Num 13) cv_v)
        (cv_if (cv_lt (cv.Num 14) cv_v) (cv_if (cv_lt (cv.Num 15) cv_v) (cv.Num 16) (cv.Num 15)) (cv.Num 14))
        (cv_if (cv_lt (cv.Num 12) cv_v) (cv.Num 13) (cv.Num 12)))
      (cv_if
        (cv_lt (cv.Num 9) cv_v)
        (cv_if (cv_lt (cv.Num 10) cv_v) (cv.Num 11) (cv.Num 10))
        (cv_if (cv_lt (cv.Num 8) cv_v) (cv.Num 9) (cv.Num 8))))
    (cv_if
      (cv_lt (cv.Num 3) cv_v)
      (cv_if
        (cv_lt (cv.Num 5) cv_v)
        (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 7) (cv.Num 6))
        (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 5) (cv.Num 4)))
      (cv_if
        (cv_lt (cv.Num 1) cv_v)
        (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 3) (cv.Num 2))
        (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 1) (cv.Num 0))))

/- HOL4: cv_encode cv_i =
cv_if (cv_ispair cv_i)
  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_i))
     (cv_if (cv_lt (cv$Num 21) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 24) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 26) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 28) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if
                          (cv_if (cv_not_byte (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_eq (cv_snd (cv_snd (cv_snd cv_i))) (cv$Num 0)) (cv$Num 1) (cv_is_rax (cv_fst (cv_snd (cv_snd cv_i)))))
                             (cv$Num 0))
                          (let
                             cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv$Num 16);
                             cv1 =
                               cv_e_opsize
                                 (cv$Pair (cv_fst (cv_snd cv_i))
                                    (cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv$Num 1) (cv$Num 0)))
                           in
                             cv_if (cv_ispair cv1)
                               (cv_if (cv_eq (cv_snd cv1) (cv$Num 1))
                                  (cv_APPEND (cv_fst cv1)
                                     (cv$Pair
                                        (cv_add (cv_mul (cv$Num 18) (cv_exp (cv$Num 2) (cv$Num 3)))
                                           (cv_mod
                                              (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0)))
                                              (cv$Num 8))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                          (cv_e_gen_rm_reg
                             (cv$Pair (cv_fst (cv_snd cv_i))
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                      (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 134) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv_fst (cv_snd cv_i))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 192) (cv$Num 0))))))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_lt (cv$Num 25) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_snd cv_i))) (cv$Num 0)
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 159) (cv$Num 0))))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 158) (cv$Num 0))))))))
                                (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 157) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 156) (cv$Num 0)))))))))
                             (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 155) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 154) (cv$Num 0))))))))
                                (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 153) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 152) (cv$Num 0))))))))))
                          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 151) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 150) (cv$Num 0))))))))
                                (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 149) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 148) (cv$Num 0)))))))))
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 147) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 146) (cv$Num 0))))))))
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 145) (cv$Num 0)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 144) (cv$Num 0)))))))))))
                       (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_eq (cv_snd cv_i) (cv$Num 0)) (cv$Pair (cv$Num 195) (cv$Num 0))
                    (let
                       cv0 = cv_e_imm16 (cv_snd cv_i)
                     in
                       cv_if (cv_ispair cv0) (cv$Pair (cv$Num 194) (cv$Pair (cv_fst cv0) (cv_snd cv0))) (cv$Num 0)))))
           (cv_if (cv_lt (cv$Num 22) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 23) (cv_fst cv_i))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                       (let
                          cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv$Num 16)
                        in
                          cv_APPEND
                            (cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv$Pair (cv$Num 73) (cv$Num 0)) (cv$Num 0))
                            (cv$Pair
                               (cv_add (cv_mul (cv$Num 10) (cv_exp (cv$Num 2) (cv$Num 3)))
                                  (cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0)))
                                     (cv$Num 8))) (cv$Num 0)))
                       (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                          (cv_e_opc (cv$Pair (cv$Num 255) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_i))))))) (cv$Num 0)))
                    (cv_if (cv_ispair (cv_snd cv_i))
                       (let
                          cv0 = cv_e_imm_8_32 (cv_snd (cv_snd cv_i))
                        in
                          cv_if (cv_ispair cv0)
                            (cv_if (cv_eq (cv_fst cv0) (cv$Num 1)) (cv$Pair (cv$Num 106) (cv_snd cv0))
                               (cv_if (cv_eq (cv_fst cv0) (cv$Num 4)) (cv$Pair (cv$Num 104) (cv_snd cv0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                    (let
                       cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_snd cv_i))) (cv$Num 16)
                     in
                       cv_APPEND (cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv$Pair (cv$Num 73) (cv$Num 0)) (cv$Num 0))
                         (cv$Pair
                            (cv_add (cv_mul (cv$Num 11) (cv_exp (cv$Num 2) (cv$Num 3)))
                               (cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4)))) (cv_exp (cv$Num 2) (cv$Num 0)))
                                  (cv$Num 8))) (cv$Num 0)))
                    (cv_if (cv_ispair (cv_snd cv_i))
                       (cv_e_opc (cv$Pair (cv$Num 143) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv_i)))))) (cv$Num 0))))
              (cv_znop (cv_snd cv_i))))
        (cv_if (cv_lt (cv$Num 18) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 19) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 20) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv_fst (cv_snd cv_i))
                          (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Pair (cv$Num 4) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                          (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                             (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                (cv_if
                                   (cv_if (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 1))) (cv$Num 0))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                            (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                               (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                  (cv$Pair (cv$Num 182)
                                                     (cv$Pair (cv$Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 0)) (cv$Num 1) (cv$Num 0)))))))))
                                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                       (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                          (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv_if
                                   (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i)))
                                      (cv_Zsize_width (cv$Pair (cv$Num 3) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                         (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                            (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                               (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                  (cv$Pair (cv$Num 190)
                                                     (cv$Pair (cv$Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 0)) (cv$Num 1) (cv$Num 0)))))))))
                                   (cv$Num 0))
                                (cv_if (cv_lt (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv_if (cv_lt (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv_if (cv_ispair (cv_fst (cv_snd cv_i)))
                                         (cv_if
                                            (cv_lt (cv_Zsize_width (cv$Pair (cv$Num 3) (cv_snd (cv_fst (cv_snd cv_i))))) (cv_Zsize_width (cv$Num 2)))
                                            (cv_e_gen_rm_reg
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                                     (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                        (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                           (cv$Pair (cv$Num 190) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                                            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i))) (cv$Num 0)
                                               (cv_e_gen_rm_reg
                                                  (cv$Pair (cv$Num 2)
                                                     (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                                        (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 99) (cv$Num 0))))))))
                                            (cv_if (cv_lt (cv_Zsize_width (cv$Num 0)) (cv_Zsize_width (cv$Num 2)))
                                               (cv_e_gen_rm_reg
                                                  (cv$Pair (cv$Num 2)
                                                     (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                                        (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                           (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                              (cv$Pair (cv$Num 190) (cv$Pair (cv$Num 1) (cv$Num 1)))))))) (cv$Num 0))))
                                      (cv_if (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv$Num 1)))
                                         (cv_e_gen_rm_reg
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                                  (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                     (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                        (cv$Pair (cv$Num 190)
                                                           (cv$Pair (cv$Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 0)) (cv$Num 1) (cv$Num 0)))))))))
                                         (cv$Num 0)))
                                   (cv_if (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv$Num 0)))
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                               (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                  (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                     (cv$Pair (cv$Num 190)
                                                        (cv$Pair (cv$Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 0)) (cv$Num 1) (cv$Num 0)))))))))
                                      (cv$Num 0)))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 16) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 17) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_snd cv_i)))
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                               (cv_e_gen_rm_reg
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                     (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                        (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 136) (cv$Num 0))))))) (cv$Num 0))
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                                  (let
                                                     cv0 = cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))) (cv$Num 16);
                                                     cv1 =
                                                       cv_e_opsize_imm
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                            (cv$Pair
                                                               (cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv$Num 1)
                                                                  (cv$Num 0)) (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0))))
                                                   in
                                                     cv_if (cv_ispair cv1)
                                                       (cv_if (cv_ispair (cv_snd cv1))
                                                          (cv_if (cv_ispair (cv_snd (cv_snd cv1)))
                                                             (cv_APPEND
                                                                (cv_APPEND (cv_fst (cv_snd cv1))
                                                                   (cv$Pair
                                                                      (cv_add (cv_mul (cv$Num 11) (cv_exp (cv$Num 2) (cv$Num 4)))
                                                                         (cv_add
                                                                            (cv_mul (cv_mod (cv_fst (cv_snd (cv_snd cv1))) (cv$Num 2))
                                                                               (cv_exp (cv$Num 2) (cv$Num 3)))
                                                                            (cv_mod
                                                                               (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                                                  (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)))) (cv$Num 0)))
                                                                (cv_snd (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                                  (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                     (cv_e_rm_imm
                                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                           (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                                 (cv$Pair (cv$Num 0) (cv$Num 198)))))) (cv$Num 0))) (cv$Num 0)))
                                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                               (cv_e_gen_rm_reg
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                     (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                        (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                           (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 138) (cv$Num 0))))))) (cv$Num 0)) (cv$Num 0)))
                                      (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                        (cv_e_gen_rm_reg
                                                           (cv$Pair (cv$Num 2)
                                                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                                 (cv$Pair
                                                                    (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                                       (cv$Num 16))
                                                                    (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                       (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 15)))))))) (cv$Num 0))
                                                     (cv$Num 0)))
                                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                        (cv_e_gen_rm_reg
                                                           (cv$Pair (cv$Num 1)
                                                              (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                                 (cv$Pair
                                                                    (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                                       (cv$Num 16))
                                                                    (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                       (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 15)))))))) (cv$Num 0))
                                                     (cv$Num 0))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 15)))))))) (cv$Num 0)) (cv$Num 0))))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 14)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 14)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 14)))))))) (cv$Num 0)) (cv$Num 0))))))
                                (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 13)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 13)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 13)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 12)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 12)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 12)))))))) (cv$Num 0)) (cv$Num 0)))))))
                             (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 11)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 11)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 11)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 10)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 10)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 10)))))))) (cv$Num 0)) (cv$Num 0))))))
                                (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 9)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 9)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 9)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 8)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 8)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 8)))))))) (cv$Num 0)) (cv$Num 0))))))))
                          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 7)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 7)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 7)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 6)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 6)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 6)))))))) (cv$Num 0)) (cv$Num 0))))))
                                (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 5)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 5)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 5)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 4)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 4)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 4)))))))) (cv$Num 0)) (cv$Num 0)))))))
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 3)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 3)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 3)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 2)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 2)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 2)))))))) (cv$Num 0)) (cv$Num 0))))))
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 1)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 1)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 1)))))))) (cv$Num 0)) (cv$Num 0)))))
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 2)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0)))
                                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                     (cv_e_gen_rm_reg
                                                        (cv$Pair (cv$Num 1)
                                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                              (cv$Pair
                                                                 (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                                 (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                    (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0))))
                                         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 0)
                                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                  (cv_e_gen_rm_reg
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                           (cv$Pair
                                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                              (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                                                 (cv$Pair (cv$Num 64) (cv$Pair (cv$Num 1) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0)))))))))
                       (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_i)))
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0)))))))
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0))))))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_e_opc (cv$Pair (cv$Num 254) (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd cv_i))))))
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                   (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0)))))))
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0))))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0)))))))))
                             (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_e_opc (cv$Pair (cv$Num 254) (cv$Pair (cv$Num 1) (cv_snd (cv_snd (cv_snd cv_i))))))
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                   (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0)))))))
                                      (cv_e_gen_rm_reg
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0))))))))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 255) (cv$Num 0))))))))))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (let
                    cv0 = cv_e_imm8 (cv_snd (cv_snd cv_i))
                  in
                    cv_if (cv_ispair cv0)
                      (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd cv_i)))
                         (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd cv_i)))
                            (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd cv_i)))
                               (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd cv_i)))
                                  (cv_if (cv_lt (cv$Num 15) (cv_fst (cv_snd cv_i))) (cv$Pair (cv$Num 226) (cv$Pair (cv_fst cv0) (cv_snd cv0)))
                                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                         (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_i)))
                            (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd cv_i))) (cv$Num 0)
                               (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_i))) (cv$Pair (cv$Num 224) (cv$Pair (cv_fst cv0) (cv_snd cv0)))
                                  (cv$Pair (cv$Num 225) (cv$Pair (cv_fst cv0) (cv_snd cv0))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))))
     (cv_if (cv_lt (cv$Num 7) (cv_fst cv_i))
        (cv_if (cv_lt (cv$Num 10) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 12) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 13) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_fst (cv_snd cv_i))) (cv$Num 0)
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 0)
                                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv_e_gen_rm_reg
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                     (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 16))
                                                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 141) (cv$Num 0))))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                                (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 0)
                                         (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv_e_gen_rm_reg
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                     (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 16))
                                                        (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 141) (cv$Num 0))))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 0)
                             (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                   (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 0)
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                         (cv_e_gen_rm_reg
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                  (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 16))
                                                     (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 141) (cv$Num 0))))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))))
                    (cv$Num 0)) (cv_e_opc (cv$Pair (cv$Num 255) (cv$Pair (cv$Num 4) (cv_snd cv_i)))))
              (cv_if (cv_lt (cv$Num 11) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (let
                       cv0 = cv_e_imm_8_32 (cv_snd (cv_snd cv_i))
                     in
                       cv_if (cv_ispair cv0)
                         (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 16))
                            (cv_if (cv_eq (cv_fst cv0) (cv$Num 1)) (cv$Pair (cv$Num 235) (cv_snd cv0))
                               (cv_if (cv_eq (cv_fst cv0) (cv$Num 4)) (cv$Pair (cv$Num 233) (cv_snd cv0)) (cv$Num 0)))
                            (cv_if (cv_eq (cv_fst cv0) (cv$Num 1))
                               (cv$Pair
                                  (cv_add (cv_mul (cv$Num 7) (cv_exp (cv$Num 2) (cv$Num 4)))
                                     (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_i))) (cv$Num 16))) (cv_snd cv0))
                               (cv_if (cv_eq (cv_fst cv0) (cv$Num 4))
                                  (cv$Pair (cv$Num 15)
                                     (cv$Pair
                                        (cv_add (cv_mul (cv$Num 8) (cv_exp (cv$Num 2) (cv$Num 4)))
                                           (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_i))) (cv$Num 16))) (cv_snd cv0))) (cv$Num 0)))) (cv$Num 0))
                    (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_ispair (cv_fst (cv_snd cv_i))) (cv$Num 0)
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                   (let
                                      cv0 = cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                    in
                                      cv_if (cv_ispair cv0)
                                        (cv_if (cv_eq (cv_fst cv0) (cv$Num 1))
                                           (cv_APPEND
                                              (cv_e_gen_rm_reg
                                                 (cv$Pair (cv$Num 2)
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                       (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 107) (cv$Num 0))))))) (cv_snd cv0))
                                           (cv_if (cv_eq (cv_fst cv0) (cv$Num 4))
                                              (cv_APPEND
                                                 (cv_e_gen_rm_reg
                                                    (cv$Pair (cv$Num 2)
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                          (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Num 0))))))) (cv_snd cv0)) (cv$Num 0)))
                                        (cv$Num 0)) (cv$Num 0))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                   (let
                                      cv0 = cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                    in
                                      cv_if (cv_ispair cv0)
                                        (cv_if (cv_eq (cv_fst cv0) (cv$Num 1))
                                           (cv_APPEND
                                              (cv_e_gen_rm_reg
                                                 (cv$Pair (cv$Num 1)
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                       (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 107) (cv$Num 0))))))) (cv_snd cv0))
                                           (cv_if (cv_eq (cv_fst cv0) (cv$Num 4))
                                              (cv_APPEND
                                                 (cv_e_gen_rm_reg
                                                    (cv$Pair (cv$Num 1)
                                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                          (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Num 0))))))) (cv_snd cv0)) (cv$Num 0)))
                                        (cv$Num 0)) (cv$Num 0)))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                (let
                                   cv0 = cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                                 in
                                   cv_if (cv_ispair cv0)
                                     (cv_if (cv_eq (cv_fst cv0) (cv$Num 1))
                                        (cv_APPEND
                                           (cv_e_gen_rm_reg
                                              (cv$Pair (cv$Num 0)
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                    (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                       (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 107) (cv$Num 0))))))) (cv_snd cv0))
                                        (cv_if (cv_eq (cv_fst cv0) (cv$Num 4))
                                           (cv_APPEND
                                              (cv_e_gen_rm_reg
                                                 (cv$Pair (cv$Num 0)
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                                       (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 105) (cv$Num 0))))))) (cv_snd cv0)) (cv$Num 0)))
                                     (cv$Num 0)) (cv$Num 0)))) (cv$Num 0)) (cv$Num 0))))
           (cv_if (cv_lt (cv$Num 8) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 9) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_ispair (cv_fst (cv_snd cv_i))) (cv$Num 0)
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i)))
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_i)))
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 175) (cv$Num 0)))))))
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 175) (cv$Num 0))))))))
                             (cv_e_gen_rm_reg
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv_snd (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                         (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 175) (cv$Num 0))))))))) (cv$Num 0)) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv_fst (cv_snd cv_i))
                          (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0))))))) (cv$Num 0)))
              (cv_if (cv_ispair (cv_snd cv_i))
                 (cv_e_gen_rm_reg
                    (cv$Pair (cv_fst (cv_snd cv_i))
                       (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Pair (cv$Num 7) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0))))))) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 2) (cv_fst cv_i))
           (cv_if (cv_lt (cv$Num 3) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 6) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_e_gen_rm_reg
                       (cv$Pair (cv_fst (cv_snd cv_i))
                          (cv$Pair (cv_snd (cv_snd cv_i)) (cv$Pair (cv$Num 6) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 246) (cv$Num 0))))))) (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_e_gen_rm_reg
                          (cv$Pair (cv_fst (cv_snd cv_i))
                             (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv$Num 16))
                                   (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0)) (cv$Pair (cv$Num 176) (cv$Num 0))))))) (cv$Num 0)) (cv$Num 0)))
              (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_i))) (cv_e_opc (cv$Pair (cv$Num 255) (cv$Pair (cv$Num 2) (cv_snd (cv_snd cv_i)))))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (let
                       cv0 = cv_e_imm32 (cv_snd (cv_snd cv_i))
                     in
                       cv_if (cv_ispair cv0) (cv$Pair (cv$Num 232) (cv$Pair (cv_fst cv0) (cv_snd cv0))) (cv$Num 0)) (cv$Num 0))))
           (cv_if (cv_lt (cv$Num 0) (cv_fst cv_i))
              (cv_if (cv_lt (cv$Num 1) (cv_fst cv_i))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_e_gen_rm_reg
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                         (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                            (cv$Pair (cv$Pair (cv$Num 15) (cv$Num 0))
                                               (cv$Pair
                                                  (cv_add (cv_mul (cv$Num 5) (cv_exp (cv$Num 2) (cv$Num 5)))
                                                     (cv_add
                                                        (cv_mul (cv_mod (cv_Zbit_test_name2num (cv_fst (cv_snd cv_i))) (cv$Num 4))
                                                           (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 3))) (cv$Num 0))))))) (cv$Num 0))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_e_rm_imm8b
                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                         (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv$Pair (cv_mod (cv_Zbit_test_name2num (cv_fst (cv_snd cv_i))) (cv$Num 16))
                                               (cv$Pair (cv$Num 15) (cv$Pair (cv$Num 186) (cv$Num 0)))))))) (cv$Num 0))) (cv$Num 0)) (cv$Num 0))
                    (cv$Num 0))
                 (cv_if (cv_ispair (cv_snd cv_i))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_i)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 14))
                                   (cv_e_gen_rm_reg
                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                               (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 132) (cv$Num 0)))))))
                                   (let
                                      cv0 = cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv$Num 16)
                                    in
                                      cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2))
                                        (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 1))
                                           (cv_e_gen_rm_reg
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                    (cv$Pair (cv_word_and (cv$Num 7) cv0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 210) (cv$Num 0)))))))
                                           (cv$Num 0))
                                        (cv_e_gen_rm_reg
                                           (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                 (cv$Pair (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                    (cv$Pair (cv$Num 0)
                                                       (cv$Pair
                                                          (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                                             (cv_add
                                                                (cv_mul
                                                                   (cv_mod
                                                                      (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                                         (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3)))
                                                                (cv$Num 0))) (cv$Num 0))))))))) (cv$Num 0))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv$Num 14))
                                   (cv_if (cv_is_rax (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                      (cv_e_rax_imm
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 168))))
                                      (cv_e_rm_imm
                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                               (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Pair (cv$Num 0) (cv$Num 246)))))))
                                   (let
                                      cv0 = cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv$Num 16)
                                    in
                                      cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2))
                                        (cv_if (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Num 1))
                                           (cv_e_gen_rm_reg
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                    (cv$Pair (cv_word_and (cv$Num 7) cv0) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 208) (cv$Num 0)))))))
                                           (cv_e_rm_imm8
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                    (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                       (cv$Pair (cv_word_and (cv$Num 7) cv0) (cv$Num 192)))))))
                                        (cv_if
                                           (cv_if (cv_not_byte (cv_fst (cv_snd (cv_snd cv_i))))
                                              (cv_sub (cv$Num 1) (cv_eq (cv_e_imm8 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 0)))
                                              (cv$Num 0))
                                           (cv_e_rm_imm8
                                              (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                    (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Pair cv0 (cv$Num 131))))))
                                           (cv_if (cv_is_rax (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                              (cv_e_rax_imm
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                    (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                       (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                                          (cv_add
                                                             (cv_mul
                                                                (cv_mod
                                                                   (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                                      (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3)))
                                                             (cv$Num 4))))))
                                              (cv_e_rm_imm
                                                 (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                                       (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv$Pair cv0 (cv$Num 128))))))))))
                                (cv$Num 0)))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (let
                                   cv0 = cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv$Num 16)
                                 in
                                   cv_if (cv_mod (cv_div cv0 (cv_exp (cv$Num 2) (cv$Num 3))) (cv$Num 2)) (cv$Num 0)
                                     (cv_e_gen_rm_reg
                                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_i)))
                                           (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                              (cv$Pair (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv$Num 16))
                                                 (cv$Pair (cv$Num 0)
                                                    (cv$Pair
                                                       (cv_add (cv_mul (cv$Num 0) (cv_exp (cv$Num 2) (cv$Num 6)))
                                                          (cv_add
                                                             (cv_mul
                                                                (cv_mod
                                                                   (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 3) (cv$Num 4))))
                                                                      (cv_exp (cv$Num 2) (cv$Num 0))) (cv$Num 8)) (cv_exp (cv$Num 2) (cv$Num 3)))
                                                             (cv$Num 2))) (cv$Num 0)))))))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)))
              (cv_encode_sse (cv_snd cv_i))))))
  (cv_if (cv_lt (cv$Num 5) cv_i) (cv_if (cv_lt (cv$Num 15) cv_i) (cv$Pair (cv$Num 249) (cv$Num 0)) (cv$Pair (cv$Num 201) (cv$Num 0)))
     (cv_if (cv_lt (cv$Num 4) cv_i) (cv$Pair (cv$Num 245) (cv$Num 0)) (cv$Pair (cv$Num 248) (cv$Num 0)))) -/
def cv_encode (cv_i : cv) : cv :=
  cv_if
    (cv_ispair cv_i)
    (cv_if
      (cv_lt (cv.Num 14) (cv_fst cv_i))
      (cv_if
        (cv_lt (cv.Num 21) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 24) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 26) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 28) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_if
                      (cv_not_byte (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_eq (cv_snd (cv_snd (cv_snd cv_i))) (cv.Num 0))
                        (cv.Num 1)
                        (cv_is_rax (cv_fst (cv_snd (cv_snd cv_i)))))
                      (cv.Num 0))
                    (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv.Num 16)
                     let cv2 := cv_e_opsize
                         (cv.Pair
                           (cv_fst (cv_snd cv_i))
                           (cv_if (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2)) (cv.Num 1) (cv.Num 0)))
                     cv_if
                       (cv_ispair cv2)
                       (cv_if
                         (cv_eq (cv_snd cv2) (cv.Num 1))
                         (cv_APPEND
                           (cv_fst cv2)
                           (cv.Pair
                             (cv_add
                               (cv_mul (cv.Num 18) (cv_exp (cv.Num 2) (cv.Num 3)))
                               (cv_mod
                                 (cv_div
                                   (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                   (cv_exp (cv.Num 2) (cv.Num 0)))
                                 (cv.Num 8)))
                             (cv.Num 0)))
                         (cv.Num 0))
                       (cv.Num 0))
                    (cv_e_gen_rm_reg
                      (cv.Pair
                        (cv_fst (cv_snd cv_i))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                            (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 134) (cv.Num 0))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv_fst (cv_snd cv_i))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 192) (cv.Num 0)))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_lt (cv.Num 25) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_lt (cv.Num 15) (cv_fst (cv_snd cv_i)))
                            (cv.Num 0)
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd cv_i)))
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 159) (cv.Num 0))))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 158) (cv.Num 0))))))))
                        (cv_if
                          (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 157) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 156) (cv.Num 0)))))))))
                      (cv_if
                        (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 155) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 154) (cv.Num 0))))))))
                        (cv_if
                          (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 153) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 152) (cv.Num 0))))))))))
                    (cv_if
                      (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 151) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 150) (cv.Num 0))))))))
                        (cv_if
                          (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 149) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 148) (cv.Num 0)))))))))
                      (cv_if
                        (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 147) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 146) (cv.Num 0))))))))
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 145) (cv.Num 0)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 144) (cv.Num 0)))))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_eq (cv_snd cv_i) (cv.Num 0))
                (cv.Pair (cv.Num 195) (cv.Num 0))
                (let cv1 := cv_e_imm16 (cv_snd cv_i)
                 cv_if (cv_ispair cv1) (cv.Pair (cv.Num 194) (cv.Pair (cv_fst cv1) (cv_snd cv1))) (cv.Num 0)))))
          (cv_if
            (cv_lt (cv.Num 22) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 23) (cv_fst cv_i))
              (cv_if
                (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                  (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv.Num 16)
                   cv_APPEND
                     (cv_if
                       (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                       (cv.Pair (cv.Num 73) (cv.Num 0))
                       (cv.Num 0))
                     (cv.Pair
                       (cv_add
                         (cv_mul (cv.Num 10) (cv_exp (cv.Num 2) (cv.Num 3)))
                         (cv_mod
                           (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 0)))
                           (cv.Num 8)))
                       (cv.Num 0)))
                  (cv_if
                    (cv_ispair (cv_snd (cv_snd cv_i)))
                    (cv_e_opc (cv.Pair (cv.Num 255) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_i)))))))
                    (cv.Num 0)))
                (cv_if
                  (cv_ispair (cv_snd cv_i))
                  (let cv1 := cv_e_imm_8_32 (cv_snd (cv_snd cv_i))
                   cv_if
                     (cv_ispair cv1)
                     (cv_if
                       (cv_eq (cv_fst cv1) (cv.Num 1))
                       (cv.Pair (cv.Num 106) (cv_snd cv1))
                       (cv_if (cv_eq (cv_fst cv1) (cv.Num 4)) (cv.Pair (cv.Num 104) (cv_snd cv1)) (cv.Num 0)))
                     (cv.Num 0))
                  (cv.Num 0)))
              (cv_if
                (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_snd cv_i))) (cv.Num 16)
                 cv_APPEND
                   (cv_if
                     (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                     (cv.Pair (cv.Num 73) (cv.Num 0))
                     (cv.Num 0))
                   (cv.Pair
                     (cv_add
                       (cv_mul (cv.Num 11) (cv_exp (cv.Num 2) (cv.Num 3)))
                       (cv_mod
                         (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4)))) (cv_exp (cv.Num 2) (cv.Num 0)))
                         (cv.Num 8)))
                     (cv.Num 0)))
                (cv_if
                  (cv_ispair (cv_snd cv_i))
                  (cv_e_opc (cv.Pair (cv.Num 143) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv_i))))))
                  (cv.Num 0))))
            (cv_znop (cv_snd cv_i))))
        (cv_if
          (cv_lt (cv.Num 18) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 19) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 20) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv_fst (cv_snd cv_i))
                    (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Pair (cv.Num 4) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0)))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                    (cv.Num 0)
                    (cv_if
                      (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                        (cv_if
                          (cv_if
                            (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv_snd (cv_snd (cv_snd cv_i)))))
                            (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 1)))
                            (cv.Num 0))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd cv_i)))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                (cv.Pair
                                  (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 15) (cv.Num 0))
                                    (cv.Pair
                                      (cv.Num 182)
                                      (cv.Pair (cv.Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 0)) (cv.Num 1) (cv.Num 0)))))))))
                          (cv.Num 0))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_if
                (cv_ispair (cv_snd (cv_snd cv_i)))
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_i)))))
                  (cv.Num 0)
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                    (cv_if
                      (cv_ispair (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                        (cv_if
                          (cv_lt
                            (cv_Zsize_width (cv_fst (cv_snd cv_i)))
                            (cv_Zsize_width (cv.Pair (cv.Num 3) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                (cv.Pair
                                  (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                  (cv.Pair
                                    (cv.Pair (cv.Num 15) (cv.Num 0))
                                    (cv.Pair
                                      (cv.Num 190)
                                      (cv.Pair (cv.Num 1) (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 0)) (cv.Num 1) (cv.Num 0)))))))))
                          (cv.Num 0))
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv_if
                            (cv_lt (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv_if
                              (cv_ispair (cv_fst (cv_snd cv_i)))
                              (cv_if
                                (cv_lt
                                  (cv_Zsize_width (cv.Pair (cv.Num 3) (cv_snd (cv_fst (cv_snd cv_i)))))
                                  (cv_Zsize_width (cv.Num 2)))
                                (cv_e_gen_rm_reg
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                      (cv.Pair
                                        (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                        (cv.Pair
                                          (cv.Pair (cv.Num 15) (cv.Num 0))
                                          (cv.Pair (cv.Num 190) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                                (cv.Num 0))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                                (cv_if
                                  (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                                  (cv.Num 0)
                                  (cv_e_gen_rm_reg
                                    (cv.Pair
                                      (cv.Num 2)
                                      (cv.Pair
                                        (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                        (cv.Pair
                                          (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 99) (cv.Num 0))))))))
                                (cv_if
                                  (cv_lt (cv_Zsize_width (cv.Num 0)) (cv_Zsize_width (cv.Num 2)))
                                  (cv_e_gen_rm_reg
                                    (cv.Pair
                                      (cv.Num 2)
                                      (cv.Pair
                                        (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                        (cv.Pair
                                          (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 15) (cv.Num 0))
                                            (cv.Pair (cv.Num 190) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                  (cv.Num 0))))
                            (cv_if
                              (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv.Num 1)))
                              (cv_e_gen_rm_reg
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair
                                    (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                    (cv.Pair
                                      (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                      (cv.Pair
                                        (cv.Pair (cv.Num 15) (cv.Num 0))
                                        (cv.Pair
                                          (cv.Num 190)
                                          (cv.Pair
                                            (cv.Num 1)
                                            (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 0)) (cv.Num 1) (cv.Num 0)))))))))
                              (cv.Num 0)))
                          (cv_if
                            (cv_lt (cv_Zsize_width (cv_fst (cv_snd cv_i))) (cv_Zsize_width (cv.Num 0)))
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))
                                  (cv.Pair
                                    (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_fst (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                    (cv.Pair
                                      (cv.Pair (cv.Num 15) (cv.Num 0))
                                      (cv.Pair
                                        (cv.Num 190)
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv_if (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 0)) (cv.Num 1) (cv.Num 0)))))))))
                            (cv.Num 0))))
                      (cv.Num 0))
                    (cv.Num 0)))
                (cv.Num 0))
              (cv.Num 0)))
          (cv_if
            (cv_lt (cv.Num 16) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 17) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_lt (cv.Num 15) (cv_fst (cv_snd cv_i)))
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv_e_gen_rm_reg
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv.Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                        (cv.Pair
                                          (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 136) (cv.Num 0)))))))
                                  (cv.Num 0))
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv_if
                                    (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                    (let cv1 := cv_mod (cv_Zreg2num (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))) (cv.Num 16)
                                     let cv2 := cv_e_opsize_imm
                                         (cv.Pair
                                           (cv_fst (cv_snd (cv_snd cv_i)))
                                           (cv.Pair
                                             (cv_if
                                               (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                                               (cv.Num 1)
                                               (cv.Num 0))
                                             (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 0))))
                                     cv_if
                                       (cv_ispair cv2)
                                       (cv_if
                                         (cv_ispair (cv_snd cv2))
                                         (cv_if
                                           (cv_ispair (cv_snd (cv_snd cv2)))
                                           (cv_APPEND
                                             (cv_APPEND
                                               (cv_fst (cv_snd cv2))
                                               (cv.Pair
                                                 (cv_add
                                                   (cv_mul (cv.Num 11) (cv_exp (cv.Num 2) (cv.Num 4)))
                                                   (cv_add
                                                     (cv_mul
                                                       (cv_mod (cv_fst (cv_snd (cv_snd cv2))) (cv.Num 2))
                                                       (cv_exp (cv.Num 2) (cv.Num 3)))
                                                     (cv_mod
                                                       (cv_div
                                                         (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                                         (cv_exp (cv.Num 2) (cv.Num 0)))
                                                       (cv.Num 8))))
                                                 (cv.Num 0)))
                                             (cv_snd (cv_snd (cv_snd cv2))))
                                           (cv.Num 0))
                                         (cv.Num 0))
                                       (cv.Num 0))
                                    (cv_if
                                      (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                      (cv_e_rm_imm
                                        (cv.Pair
                                          (cv_fst (cv_snd (cv_snd cv_i)))
                                          (cv.Pair
                                            (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))))
                                            (cv.Pair
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                              (cv.Pair (cv.Num 0) (cv.Num 198))))))
                                      (cv.Num 0)))
                                  (cv.Num 0)))
                              (cv_if
                                (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv_e_gen_rm_reg
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd cv_i)))
                                      (cv.Pair
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                        (cv.Pair
                                          (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                          (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 138) (cv.Num 0)))))))
                                  (cv.Num 0))
                                (cv.Num 0)))
                            (cv_if
                              (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv.Num 0)
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv.Num 0)
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv_if
                                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                        (cv_e_gen_rm_reg
                                          (cv.Pair
                                            (cv.Num 2)
                                            (cv.Pair
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                              (cv.Pair
                                                (cv_mod
                                                  (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                  (cv.Num 16))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 15) (cv.Num 0))
                                                  (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 15))))))))
                                        (cv.Num 0))
                                      (cv.Num 0)))
                                  (cv_if
                                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv.Num 0)
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                      (cv_if
                                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                        (cv_e_gen_rm_reg
                                          (cv.Pair
                                            (cv.Num 1)
                                            (cv.Pair
                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                              (cv.Pair
                                                (cv_mod
                                                  (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                                  (cv.Num 16))
                                                (cv.Pair
                                                  (cv.Pair (cv.Num 15) (cv.Num 0))
                                                  (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 15))))))))
                                        (cv.Num 0))
                                      (cv.Num 0))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 0)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 15))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 14))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 14))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 14))))))))
                                    (cv.Num 0))
                                  (cv.Num 0))))))
                        (cv_if
                          (cv_lt (cv.Num 12) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 13))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 13))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 13))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 12))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 12))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 12))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))))
                      (cv_if
                        (cv_lt (cv.Num 9) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 10) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 11))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 11))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 11))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 10))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 10))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 10))))))))
                                    (cv.Num 0))
                                  (cv.Num 0))))))
                        (cv_if
                          (cv_lt (cv.Num 8) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 9))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 9))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 9))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 8))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 8))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 8))))))))
                                    (cv.Num 0))
                                  (cv.Num 0))))))))
                    (cv_if
                      (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 6) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 7))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 7))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 7))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 6))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 6))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 6))))))))
                                    (cv.Num 0))
                                  (cv.Num 0))))))
                        (cv_if
                          (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 5))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 5))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 5))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 4))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 4))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 4))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))))
                      (cv_if
                        (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 3))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 3))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 3))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 2))))))))
                                    (cv.Num 0))
                                  (cv.Num 0))))))
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 1))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv.Num 0)
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                              (cv_if
                                (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 2)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                                      (cv.Num 0))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Num 0)
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                    (cv_if
                                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                      (cv_e_gen_rm_reg
                                        (cv.Pair
                                          (cv.Num 1)
                                          (cv.Pair
                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                            (cv.Pair
                                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                              (cv.Pair
                                                (cv.Pair (cv.Num 15) (cv.Num 0))
                                                (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                                      (cv.Num 0))
                                    (cv.Num 0))))
                              (cv_if
                                (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Num 0)
                                (cv_if
                                  (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                                  (cv_if
                                    (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                    (cv_e_gen_rm_reg
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                          (cv.Pair
                                            (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                            (cv.Pair
                                              (cv.Pair (cv.Num 15) (cv.Num 0))
                                              (cv.Pair (cv.Num 64) (cv.Pair (cv.Num 1) (cv.Num 0))))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_i)))
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_snd (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0)))))))
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd cv_i)))
                          (cv.Pair
                            (cv_snd (cv_snd (cv_snd cv_i)))
                            (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0))))))))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv_e_opc (cv.Pair (cv.Num 254) (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                          (cv_if
                            (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd cv_i)))
                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0)))))))
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd cv_i)))
                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0))))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0)))))))))
                      (cv_if
                        (cv_ispair (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv_e_opc (cv.Pair (cv.Num 254) (cv.Pair (cv.Num 1) (cv_snd (cv_snd (cv_snd cv_i))))))
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                          (cv_if
                            (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_i))))
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd cv_i)))
                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0)))))))
                            (cv_e_gen_rm_reg
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv_snd (cv_snd (cv_snd cv_i)))
                                  (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0))))))))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 255) (cv.Num 0)))))))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (let cv1 := cv_e_imm8 (cv_snd (cv_snd cv_i))
               cv_if
                 (cv_ispair cv1)
                 (cv_if
                   (cv_lt (cv.Num 7) (cv_fst (cv_snd cv_i)))
                   (cv_if
                     (cv_lt (cv.Num 11) (cv_fst (cv_snd cv_i)))
                     (cv_if
                       (cv_lt (cv.Num 13) (cv_fst (cv_snd cv_i)))
                       (cv_if
                         (cv_lt (cv.Num 14) (cv_fst (cv_snd cv_i)))
                         (cv_if
                           (cv_lt (cv.Num 15) (cv_fst (cv_snd cv_i)))
                           (cv.Pair (cv.Num 226) (cv.Pair (cv_fst cv1) (cv_snd cv1)))
                           (cv.Num 0))
                         (cv.Num 0))
                       (cv.Num 0))
                     (cv.Num 0))
                   (cv_if
                     (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_i)))
                     (cv_if
                       (cv_lt (cv.Num 5) (cv_fst (cv_snd cv_i)))
                       (cv.Num 0)
                       (cv_if
                         (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_i)))
                         (cv.Pair (cv.Num 224) (cv.Pair (cv_fst cv1) (cv_snd cv1)))
                         (cv.Pair (cv.Num 225) (cv.Pair (cv_fst cv1) (cv_snd cv1)))))
                     (cv.Num 0)))
                 (cv.Num 0))
              (cv.Num 0)))))
      (cv_if
        (cv_lt (cv.Num 7) (cv_fst cv_i))
        (cv_if
          (cv_lt (cv.Num 10) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 12) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 13) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_fst (cv_snd cv_i)))
                  (cv.Num 0)
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                    (cv_if
                      (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv.Num 0)
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                              (cv.Num 0)
                              (cv_if
                                (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_e_gen_rm_reg
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                      (cv.Pair
                                        (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 16))
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 141) (cv.Num 0)))))))
                                (cv.Num 0)))
                            (cv.Num 0))
                          (cv.Num 0)))
                      (cv_if
                        (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                        (cv.Num 0)
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd cv_i)))
                          (cv_if
                            (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                            (cv_if
                              (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                              (cv.Num 0)
                              (cv_if
                                (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv_e_gen_rm_reg
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                      (cv.Pair
                                        (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 16))
                                        (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 141) (cv.Num 0)))))))
                                (cv.Num 0)))
                            (cv.Num 0))
                          (cv.Num 0))))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_i))))
                      (cv.Num 0)
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd cv_i)))
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                          (cv_if
                            (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                            (cv.Num 0)
                            (cv_if
                              (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                              (cv_e_gen_rm_reg
                                (cv.Pair
                                  (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 0) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                    (cv.Pair
                                      (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 16))
                                      (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 141) (cv.Num 0)))))))
                              (cv.Num 0)))
                          (cv.Num 0))
                        (cv.Num 0)))))
                (cv.Num 0))
              (cv_e_opc (cv.Pair (cv.Num 255) (cv.Pair (cv.Num 4) (cv_snd cv_i)))))
            (cv_if
              (cv_lt (cv.Num 11) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (let cv1 := cv_e_imm_8_32 (cv_snd (cv_snd cv_i))
                 cv_if
                   (cv_ispair cv1)
                   (cv_if
                     (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 16))
                     (cv_if
                       (cv_eq (cv_fst cv1) (cv.Num 1))
                       (cv.Pair (cv.Num 235) (cv_snd cv1))
                       (cv_if (cv_eq (cv_fst cv1) (cv.Num 4)) (cv.Pair (cv.Num 233) (cv_snd cv1)) (cv.Num 0)))
                     (cv_if
                       (cv_eq (cv_fst cv1) (cv.Num 1))
                       (cv.Pair
                         (cv_add
                           (cv_mul (cv.Num 7) (cv_exp (cv.Num 2) (cv.Num 4)))
                           (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_i))) (cv.Num 16)))
                         (cv_snd cv1))
                       (cv_if
                         (cv_eq (cv_fst cv1) (cv.Num 4))
                         (cv.Pair
                           (cv.Num 15)
                           (cv.Pair
                             (cv_add
                               (cv_mul (cv.Num 8) (cv_exp (cv.Num 2) (cv.Num 4)))
                               (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_i))) (cv.Num 16)))
                             (cv_snd cv1)))
                         (cv.Num 0))))
                   (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd cv_i)))
                    (cv.Num 0)
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                          (let cv1 := cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                           cv_if
                             (cv_ispair cv1)
                             (cv_if
                               (cv_eq (cv_fst cv1) (cv.Num 1))
                               (cv_APPEND
                                 (cv_e_gen_rm_reg
                                   (cv.Pair
                                     (cv.Num 2)
                                     (cv.Pair
                                       (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                       (cv.Pair
                                         (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                         (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
                                 (cv_snd cv1))
                               (cv_if
                                 (cv_eq (cv_fst cv1) (cv.Num 4))
                                 (cv_APPEND
                                   (cv_e_gen_rm_reg
                                     (cv.Pair
                                       (cv.Num 2)
                                       (cv.Pair
                                         (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                         (cv.Pair
                                           (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                           (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Num 0)))))))
                                   (cv_snd cv1))
                                 (cv.Num 0)))
                             (cv.Num 0))
                          (cv.Num 0))
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                          (let cv1 := cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                           cv_if
                             (cv_ispair cv1)
                             (cv_if
                               (cv_eq (cv_fst cv1) (cv.Num 1))
                               (cv_APPEND
                                 (cv_e_gen_rm_reg
                                   (cv.Pair
                                     (cv.Num 1)
                                     (cv.Pair
                                       (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                       (cv.Pair
                                         (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                         (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
                                 (cv_snd cv1))
                               (cv_if
                                 (cv_eq (cv_fst cv1) (cv.Num 4))
                                 (cv_APPEND
                                   (cv_e_gen_rm_reg
                                     (cv.Pair
                                       (cv.Num 1)
                                       (cv.Pair
                                         (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                         (cv.Pair
                                           (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                           (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Num 0)))))))
                                   (cv_snd cv1))
                                 (cv.Num 0)))
                             (cv.Num 0))
                          (cv.Num 0)))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                        (let cv1 := cv_e_imm_8_32 (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))
                         cv_if
                           (cv_ispair cv1)
                           (cv_if
                             (cv_eq (cv_fst cv1) (cv.Num 1))
                             (cv_APPEND
                               (cv_e_gen_rm_reg
                                 (cv.Pair
                                   (cv.Num 0)
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                     (cv.Pair
                                       (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                       (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 107) (cv.Num 0)))))))
                               (cv_snd cv1))
                             (cv_if
                               (cv_eq (cv_fst cv1) (cv.Num 4))
                               (cv_APPEND
                                 (cv_e_gen_rm_reg
                                   (cv.Pair
                                     (cv.Num 0)
                                     (cv.Pair
                                       (cv_fst (cv_snd (cv_snd (cv_snd cv_i))))
                                       (cv.Pair
                                         (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                         (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 105) (cv.Num 0)))))))
                                 (cv_snd cv1))
                               (cv.Num 0)))
                           (cv.Num 0))
                        (cv.Num 0))))
                  (cv.Num 0))
                (cv.Num 0))))
          (cv_if
            (cv_lt (cv.Num 8) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 9) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_ispair (cv_fst (cv_snd cv_i)))
                    (cv.Num 0)
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
                      (cv_if
                        (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_i)))
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd cv_i)))
                              (cv.Pair
                                (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 175) (cv.Num 0)))))))
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_snd (cv_snd (cv_snd cv_i)))
                              (cv.Pair
                                (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                                (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 175) (cv.Num 0))))))))
                      (cv_e_gen_rm_reg
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv_snd (cv_snd (cv_snd cv_i)))
                            (cv.Pair
                              (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                              (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 175) (cv.Num 0)))))))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv_fst (cv_snd cv_i))
                    (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0)))))))
                (cv.Num 0)))
            (cv_if
              (cv_ispair (cv_snd cv_i))
              (cv_e_gen_rm_reg
                (cv.Pair
                  (cv_fst (cv_snd cv_i))
                  (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Pair (cv.Num 7) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0)))))))
              (cv.Num 0))))
        (cv_if
          (cv_lt (cv.Num 2) (cv_fst cv_i))
          (cv_if
            (cv_lt (cv.Num 3) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 6) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_e_gen_rm_reg
                  (cv.Pair
                    (cv_fst (cv_snd cv_i))
                    (cv.Pair (cv_snd (cv_snd cv_i)) (cv.Pair (cv.Num 6) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 246) (cv.Num 0)))))))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_e_gen_rm_reg
                    (cv.Pair
                      (cv_fst (cv_snd cv_i))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd cv_i)))
                        (cv.Pair
                          (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd cv_i)))) (cv.Num 16))
                          (cv.Pair (cv.Pair (cv.Num 15) (cv.Num 0)) (cv.Pair (cv.Num 176) (cv.Num 0)))))))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_if
              (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_i)))
              (cv_e_opc (cv.Pair (cv.Num 255) (cv.Pair (cv.Num 2) (cv_snd (cv_snd cv_i)))))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (let cv1 := cv_e_imm32 (cv_snd (cv_snd cv_i))
                 cv_if (cv_ispair cv1) (cv.Pair (cv.Num 232) (cv.Pair (cv_fst cv1) (cv_snd cv1))) (cv.Num 0))
                (cv.Num 0))))
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst cv_i))
            (cv_if
              (cv_lt (cv.Num 1) (cv_fst cv_i))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                    (cv_if
                      (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_e_gen_rm_reg
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                              (cv.Pair
                                (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                (cv.Pair
                                  (cv.Pair (cv.Num 15) (cv.Num 0))
                                  (cv.Pair
                                    (cv_add
                                      (cv_mul (cv.Num 5) (cv_exp (cv.Num 2) (cv.Num 5)))
                                      (cv_add
                                        (cv_mul
                                          (cv_mod (cv_Zbit_test_name2num (cv_fst (cv_snd cv_i))) (cv.Num 4))
                                          (cv_exp (cv.Num 2) (cv.Num 3)))
                                        (cv.Num 3)))
                                    (cv.Num 0)))))))
                        (cv.Num 0))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_e_rm_imm8b
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd cv_i)))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                              (cv.Pair
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Pair
                                  (cv_mod (cv_Zbit_test_name2num (cv_fst (cv_snd cv_i))) (cv.Num 16))
                                  (cv.Pair (cv.Num 15) (cv.Pair (cv.Num 186) (cv.Num 0))))))))
                        (cv.Num 0)))
                    (cv.Num 0))
                  (cv.Num 0))
                (cv.Num 0))
              (cv_if
                (cv_ispair (cv_snd cv_i))
                (cv_if
                  (cv_ispair (cv_snd (cv_snd cv_i)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                    (cv_if
                      (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd (cv_snd cv_i)))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_if
                          (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 14))
                          (cv_e_gen_rm_reg
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd cv_i)))
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                (cv.Pair
                                  (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                  (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 132) (cv.Num 0)))))))
                          (let cv1 := cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv.Num 16)
                           cv_if
                             (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                             (cv_if
                               (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 1))
                               (cv_e_gen_rm_reg
                                 (cv.Pair
                                   (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                     (cv.Pair (cv_word_and (cv.Num 7) cv1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 210) (cv.Num 0)))))))
                               (cv.Num 0))
                             (cv_e_gen_rm_reg
                               (cv.Pair
                                 (cv_fst (cv_snd (cv_snd cv_i)))
                                 (cv.Pair
                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                   (cv.Pair
                                     (cv_mod (cv_Zreg2num (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                     (cv.Pair
                                       (cv.Num 0)
                                       (cv.Pair
                                         (cv_add
                                           (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                                           (cv_add
                                             (cv_mul
                                               (cv_mod
                                                 (cv_div
                                                   (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                                   (cv_exp (cv.Num 2) (cv.Num 0)))
                                                 (cv.Num 8))
                                               (cv_exp (cv.Num 2) (cv.Num 3)))
                                             (cv.Num 0)))
                                         (cv.Num 0)))))))))
                        (cv.Num 0))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                        (cv_if
                          (cv_eq (cv_fst (cv_snd cv_i)) (cv.Num 14))
                          (cv_if
                            (cv_is_rax (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                            (cv_e_rax_imm
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd cv_i)))
                                (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 168))))
                            (cv_e_rm_imm
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd cv_i)))
                                (cv.Pair
                                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                  (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Pair (cv.Num 0) (cv.Num 246)))))))
                          (let cv1 := cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv.Num 16)
                           cv_if
                             (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                             (cv_if
                               (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Num 1))
                               (cv_e_gen_rm_reg
                                 (cv.Pair
                                   (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                     (cv.Pair (cv_word_and (cv.Num 7) cv1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 208) (cv.Num 0)))))))
                               (cv_e_rm_imm8
                                 (cv.Pair
                                   (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                     (cv.Pair
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                       (cv.Pair (cv_word_and (cv.Num 7) cv1) (cv.Num 192)))))))
                             (cv_if
                               (cv_if
                                 (cv_not_byte (cv_fst (cv_snd (cv_snd cv_i))))
                                 (cv_sub
                                   (cv.Num 1)
                                   (cv_eq (cv_e_imm8 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 0)))
                                 (cv.Num 0))
                               (cv_e_rm_imm8
                                 (cv.Pair
                                   (cv_fst (cv_snd (cv_snd cv_i)))
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                     (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Pair cv1 (cv.Num 131))))))
                               (cv_if
                                 (cv_is_rax (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))))
                                 (cv_e_rax_imm
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd cv_i)))
                                     (cv.Pair
                                       (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                       (cv_add
                                         (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                                         (cv_add
                                           (cv_mul
                                             (cv_mod
                                               (cv_div
                                                 (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                                 (cv_exp (cv.Num 2) (cv.Num 0)))
                                               (cv.Num 8))
                                             (cv_exp (cv.Num 2) (cv.Num 3)))
                                           (cv.Num 4))))))
                                 (cv_e_rm_imm
                                   (cv.Pair
                                     (cv_fst (cv_snd (cv_snd cv_i)))
                                     (cv.Pair
                                       (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                       (cv.Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i))))) (cv.Pair cv1 (cv.Num 128))))))))))
                        (cv.Num 0)))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd cv_i))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                        (let cv1 := cv_mod (cv_Zbinop_name2num (cv_fst (cv_snd cv_i))) (cv.Num 16)
                         cv_if
                           (cv_mod (cv_div cv1 (cv_exp (cv.Num 2) (cv.Num 3))) (cv.Num 2))
                           (cv.Num 0)
                           (cv_e_gen_rm_reg
                             (cv.Pair
                               (cv_fst (cv_snd (cv_snd cv_i)))
                               (cv.Pair
                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))
                                 (cv.Pair
                                   (cv_mod (cv_Zreg2num (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_i)))))) (cv.Num 16))
                                   (cv.Pair
                                     (cv.Num 0)
                                     (cv.Pair
                                       (cv_add
                                         (cv_mul (cv.Num 0) (cv_exp (cv.Num 2) (cv.Num 6)))
                                         (cv_add
                                           (cv_mul
                                             (cv_mod
                                               (cv_div
                                                 (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 3) (cv.Num 4))))
                                                 (cv_exp (cv.Num 2) (cv.Num 0)))
                                               (cv.Num 8))
                                             (cv_exp (cv.Num 2) (cv.Num 3)))
                                           (cv.Num 2)))
                                       (cv.Num 0))))))))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv.Num 0))
                (cv.Num 0)))
            (cv_encode_sse (cv_snd cv_i))))))
    (cv_if
      (cv_lt (cv.Num 5) cv_i)
      (cv_if (cv_lt (cv.Num 15) cv_i) (cv.Pair (cv.Num 249) (cv.Num 0)) (cv.Pair (cv.Num 201) (cv.Num 0)))
      (cv_if (cv_lt (cv.Num 4) cv_i) (cv.Pair (cv.Num 245) (cv.Num 0)) (cv.Pair (cv.Num 248) (cv.Num 0))))

/- HOL4: cv_x64_encode cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 26) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 28) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 29) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 28) (cv_snd cv_v))))
              (cv_if (cv_lt (cv$Num 25) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 26) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 25) (cv_snd cv_v)))))
           (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 24) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 23) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 22) (cv_snd cv_v)))))
        (cv_if (cv_lt (cv$Num 18) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 21) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 20) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 19) (cv_snd cv_v))))
           (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 18) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 17) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 16) (cv_snd cv_v))))))
     (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 14) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 13) (cv_snd cv_v))))
              (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                 (cv_if (cv_ispair (cv_snd cv_v))
                    (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 16)) (cv$Pair (cv$Num 233) (cv_e_imm32 (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 10))
                          (cv_encode (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                          (cv_APPEND
                             (cv$Pair (cv$Num 15)
                                (cv$Pair (cv_word_or (cv$Num 128) (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_v))) (cv$Num 256))) (cv$Num 0)))
                             (cv_e_imm32 (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv_encode (cv$Pair (cv$Num 11) (cv_snd cv_v)))))
           (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 10) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 9) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 8) (cv_snd cv_v)))))
        (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 7) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 6) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 3) (cv_snd cv_v))))
           (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv_encode (cv$Pair (cv$Num 2) (cv_snd cv_v))) (cv_encode (cv$Pair (cv$Num 1) (cv_snd cv_v))))
              (cv_encode (cv$Pair (cv$Num 0) (cv_snd cv_v)))))))
  (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 15) cv_v) (cv_encode (cv$Num 27)) (cv_encode (cv$Num 15)))
     (cv_if (cv_lt (cv$Num 4) cv_v) (cv_encode (cv$Num 5)) (cv_encode (cv$Num 4)))) -/
def cv_x64_encode (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_lt (cv.Num 14) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 21) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 24) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 26) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 28) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 29) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 28) (cv_snd cv_v))))
            (cv_if
              (cv_lt (cv.Num 25) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 26) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 25) (cv_snd cv_v)))))
          (cv_if
            (cv_lt (cv.Num 22) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 23) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 24) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 23) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 22) (cv_snd cv_v)))))
        (cv_if
          (cv_lt (cv.Num 18) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 19) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 20) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 21) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 20) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 19) (cv_snd cv_v))))
          (cv_if
            (cv_lt (cv.Num 16) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 17) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 18) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 17) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 16) (cv_snd cv_v))))))
      (cv_if
        (cv_lt (cv.Num 7) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 10) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 12) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 13) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 14) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 13) (cv_snd cv_v))))
            (cv_if
              (cv_lt (cv.Num 11) (cv_fst cv_v))
              (cv_if
                (cv_ispair (cv_snd cv_v))
                (cv_if
                  (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 16))
                  (cv.Pair (cv.Num 233) (cv_e_imm32 (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 10))
                    (cv_encode (cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
                    (cv_APPEND
                      (cv.Pair
                        (cv.Num 15)
                        (cv.Pair (cv_word_or (cv.Num 128) (cv_mod (cv_Zcond2num (cv_fst (cv_snd cv_v))) (cv.Num 256))) (cv.Num 0)))
                      (cv_e_imm32 (cv_snd (cv_snd cv_v))))))
                (cv.Num 0))
              (cv_encode (cv.Pair (cv.Num 11) (cv_snd cv_v)))))
          (cv_if
            (cv_lt (cv.Num 8) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 9) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 10) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 9) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 8) (cv_snd cv_v)))))
        (cv_if
          (cv_lt (cv.Num 2) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 3) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 6) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 7) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 6) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 3) (cv_snd cv_v))))
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 1) (cv_fst cv_v))
              (cv_encode (cv.Pair (cv.Num 2) (cv_snd cv_v)))
              (cv_encode (cv.Pair (cv.Num 1) (cv_snd cv_v))))
            (cv_encode (cv.Pair (cv.Num 0) (cv_snd cv_v)))))))
    (cv_if
      (cv_lt (cv.Num 5) cv_v)
      (cv_if (cv_lt (cv.Num 15) cv_v) (cv_encode (cv.Num 27)) (cv_encode (cv.Num 15)))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv_encode (cv.Num 5)) (cv_encode (cv.Num 4))))

/- HOL4: cv_MAP_x64_encode_x64_ast cv_x_v =
cv_if (cv_ispair cv_x_v) (cv$Pair (cv_x64_encode (cv_fst cv_x_v)) (cv_MAP_x64_encode_x64_ast (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_x64_encode_x64_ast (cv_x_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    cv.Pair (cv_x64_encode (cv_fst cv_x_v)) (cv_MAP_x64_encode_x64_ast (cv_snd cv_x_v))
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_is_test cv_c = cv_if (cv_eq cv_c (cv$Num 3)) (cv$Num 1) (cv_eq cv_c (cv$Num 7)) -/
def cv_is_test (cv_c : cv) : cv :=
  cv_if (cv_eq cv_c (cv.Num 3)) (cv.Num 1) (cv_eq cv_c (cv.Num 7))

/- HOL4: cv_x64_cmp cv_v =
cv_if (cv_lt (cv$Num 3) cv_v)
  (cv_if (cv_lt (cv$Num 5) cv_v) (cv_if (cv_lt (cv$Num 6) cv_v) (cv$Num 5) (cv$Num 13)) (cv_if (cv_lt (cv$Num 4) cv_v) (cv$Num 3) (cv$Num 5)))
  (cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 4) (cv$Num 12)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 2) (cv$Num 4))) -/
def cv_x64_cmp (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 3) cv_v)
    (cv_if
      (cv_lt (cv.Num 5) cv_v)
      (cv_if (cv_lt (cv.Num 6) cv_v) (cv.Num 5) (cv.Num 13))
      (cv_if (cv_lt (cv.Num 4) cv_v) (cv.Num 3) (cv.Num 5)))
    (cv_if
      (cv_lt (cv.Num 1) cv_v)
      (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 4) (cv.Num 12))
      (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 2) (cv.Num 4)))

/- HOL4: cv_x64_fix_nan_ast cv_dst =
cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Pair (cv_mod cv_dst (cv$Num 8)) (cv$Pair (cv$Num 1) (cv_mod cv_dst (cv$Num 8))))))
  (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 11) (cv$Num 5)))
     (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 24) (cv$Pair (cv_mod cv_dst (cv$Num 8)) (cv$Pair (cv$Num 1) (cv_mod cv_dst (cv$Num 8))))))
        (cv$Num 0))) -/
def cv_x64_fix_nan_ast (cv_dst : cv) : cv :=
  cv.Pair
    (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Pair (cv_mod cv_dst (cv.Num 8)) (cv.Pair (cv.Num 1) (cv_mod cv_dst (cv.Num 8))))))
    (cv.Pair
      (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 11) (cv.Num 5)))
      (cv.Pair
        (cv.Pair
          (cv.Num 0)
          (cv.Pair (cv.Num 24) (cv.Pair (cv_mod cv_dst (cv.Num 8)) (cv.Pair (cv.Num 1) (cv_mod cv_dst (cv.Num 8))))))
        (cv.Num 0)))

/- HOL4: cv_x64_sh cv_v =
cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv$Num 9) (cv$Num 15)) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 13) (cv$Num 12)) -/
def cv_x64_sh (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv.Num 9) (cv.Num 15))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 13) (cv.Num 12))

/- HOL4: cv_x64_bop cv_v =
cv_if (cv_lt (cv$Num 1) cv_v) (cv_if (cv_lt (cv$Num 2) cv_v) (cv_if (cv_lt (cv$Num 3) cv_v) (cv$Num 6) (cv$Num 1)) (cv$Num 4))
  (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 5) (cv$Num 0)) -/
def cv_x64_bop (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 1) cv_v)
    (cv_if (cv_lt (cv.Num 2) cv_v) (cv_if (cv_lt (cv.Num 3) cv_v) (cv.Num 6) (cv.Num 1)) (cv.Num 4))
    (cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 5) (cv.Num 0))

/- HOL4: cv_x64_ast cv_v =
cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
        (cv$Pair
           (cv$Pair (cv$Num 14)
              (cv$Pair (cv$Num 2)
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd cv_v)))
                       (cv$Pair (cv$Num 0)
                          (cv$Pair (cv$Num 0)
                             (cv$Pair (cv$Num 2) (cv_word_sub (cv_integer_word_i2w' (cv_snd (cv_snd cv_v))) (cv$Num 7) (cv$Num 18446744073709551616)))))))))
           (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 13) (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd cv_v)))) (cv$Num 0))) (cv$Num 0))
  (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
           (let
              cv0 =
                cv_if
                  (cv_if (cv_sub (cv$Num 1) (cv_is_test (cv_fst (cv_snd cv_v))))
                     (cv_if
                        (cv_sub (cv$Num 1)
                           (cv_word_lt (cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 18446744073709551488)
                              (cv_div (cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 9223372036854775808))
                              (cv$Num 1)))
                        (cv_sub (cv$Num 1)
                           (cv_word_lt (cv$Num 127) (cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                              (cv_div (cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 9223372036854775808))))
                        (cv$Num 0)) (cv$Num 0)) (cv$Num 10) (cv_if (cv_sub (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 0)) (cv$Num 13) (cv$Num 12))
            in
              cv$Pair
                (cv$Pair (cv$Num 1)
                   (cv$Pair (cv_if (cv_is_test (cv_fst (cv_snd cv_v))) (cv$Num 14) (cv$Num 7))
                      (cv$Pair (cv$Num 2)
                         (cv$Pair (cv$Num 1)
                            (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                               (cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                (cv$Pair
                   (cv$Pair (cv$Num 12)
                      (cv$Pair (cv_x64_cmp (cv_fst (cv_snd cv_v)))
                         (cv_word_sub (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv0 (cv$Num 18446744073709551616)))) (cv$Num 0)))
           (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv$Pair
                 (cv$Pair (cv$Num 1)
                    (cv$Pair (cv_if (cv_is_test (cv_fst (cv_snd cv_v))) (cv$Num 14) (cv$Num 7))
                       (cv$Pair (cv$Num 2)
                          (cv$Pair (cv$Num 2)
                             (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                                (cv_total_num2Zreg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                 (cv$Pair
                    (cv$Pair (cv$Num 12)
                       (cv$Pair (cv_x64_cmp (cv_fst (cv_snd cv_v)))
                          (cv_word_sub (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 9) (cv$Num 18446744073709551616))))
                    (cv$Num 0))) (cv$Num 0)))
        (cv$Pair
           (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 16) (cv_word_sub (cv_integer_word_i2w' (cv_snd cv_v)) (cv$Num 5) (cv$Num 18446744073709551616))))
           (cv$Num 0)))
     (cv_if (cv_ispair cv_v)
        (cv_if (cv_ispair (cv_snd cv_v))
           (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
              (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                 (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 14) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 6)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)))))) (cv$Num 0))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 8)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 25) (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)) (cv$Num 12))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 31) (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)) (cv$Num 12))))
                                      (cv$Num 0)))))
                          (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 23)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                               (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                (cv$Num 0))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 23)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))
                                               (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 0))))
                       (cv_if (cv_lt (cv$Num 9) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 10) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 20)
                                      (cv$Pair (cv$Pair (cv$Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)))))) (cv$Num 0))
                             (cv$Pair (cv$Pair (cv$Num 22) (cv$Num 1)) (cv$Num 0)))
                          (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 41)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8)))))))
                                (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 41)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8)))))))
                                (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                    (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 41)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8)))))))
                                (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 41)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8)))))))
                                (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 37)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))))))
                                (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 24)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 27) (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)) (cv$Num 63))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 43)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                                  (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))))))) (cv$Num 0))))))
                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 24)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 33) (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8)) (cv$Num 1))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 43)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))
                                                  (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 8))))))) (cv$Num 0))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 18)
                                      (cv$Pair (cv$Num 16)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
                                   (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 10) (cv$Num 4)))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 26)
                                            (cv$Pair (cv$Num 4)
                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                         (cv$Num 0))))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 4)
                                      (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))
                                         (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 18)
                                      (cv$Pair (cv$Num 16)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0))))))
                                   (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 10) (cv$Num 4)))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 26)
                                            (cv$Pair (cv$Num 6)
                                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                         (cv$Num 0)))))
                             (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                                (cv$Pair
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 4)
                                         (cv$Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))
                                            (cv$Pair (cv$Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 8))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 18)
                                         (cv$Pair (cv$Num 16)
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                                     (cv$Num 0))))))
                                      (cv$Pair (cv$Pair (cv$Num 12) (cv$Pair (cv$Num 10) (cv$Num 4)))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 26)
                                               (cv$Pair (cv$Num 2)
                                                  (cv$Pair (cv$Num 1)
                                                     (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))) (cv$Num 0)))))
                                (cv$Num 0))))))
                 (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                               (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) (cv$Num 0))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                               (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) (cv$Num 0)))
                       (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Pair (cv$Num 3) (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                               (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) (cv$Num 0))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                               (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)) (cv$Num 0))))
                    (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))) (cv$Num 0))
                             (cv$Num 0))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 20)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 2))))
                                (cv$Num 0)) (cv$Num 0)))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 20)
                                   (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 1))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))) (cv$Num 2))))
                                (cv$Num 0)) (cv$Num 0))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                        (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))) (cv$Num 0))
                             (cv$Num 0))))))
              (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                 (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv$Num 2))) (cv_total_num2Zreg (cv$Num 0)))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Num 15)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv$Num 2))) (cv$Num 63))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 8)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                      (cv$Num 0))))
                             (cv$Pair
                                (cv$Pair (cv$Num 10)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                         (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 26)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv_sub (cv$Num 1) (cv_lt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 4)))
                                            (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 20)
                                         (cv$Pair (cv$Pair (cv$Num 3) (cv$Num 1))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                     (cv$Pair (cv$Num 1)
                                                        (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                               (cv_if (cv_sub (cv$Num 4) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 1)
                                                  (cv$Num 2))))) (cv$Num 0)))))
                          (cv$Pair
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 5)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                            (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                               (cv$Num 0))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 26)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                   (cv$Num 0)))))
                       (cv_if (cv_lt (cv$Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv$Pair
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                            (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 18)
                                   (cv$Pair (cv$Num 16)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair
                                               (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                               (cv$Num 0))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 26)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                   (cv$Num 0))))
                          (cv$Pair
                             (cv$Pair (cv$Num 1)
                                (cv$Pair (cv$Num 7)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                            (cv$Num 1))))))
                             (cv$Pair (cv$Num 5)
                                (cv$Pair
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 18)
                                         (cv$Pair (cv$Num 16)
                                            (cv$Pair (cv$Num 1)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 1)
                                                        (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))))))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 26)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                         (cv$Num 0))))))))
                    (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv$Pair
                                (cv$Pair (cv$Num 7)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                                (cv$Num 0))
                             (cv$Pair
                                (cv$Pair (cv$Num 21)
                                   (cv$Pair (cv$Num 2)
                                      (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))) (cv$Num 0)))
                          (cv$Num 0))
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 1)
                                   (cv$Pair (cv_x64_sh (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv$Pair (cv$Num 2)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                               (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                                (cv$Num 0))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 1)
                                      (cv$Pair (cv_x64_sh (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                                   (cv$Num 0)) (cv$Num 0)))
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv$Pair
                                   (cv_if
                                      (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 4))
                                         (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv_int_neg (cv$Num 1)))
                                         (cv$Num 0))
                                      (cv$Pair (cv$Num 17)
                                         (cv$Pair (cv$Num 2)
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                      (cv$Pair (cv$Num 1)
                                         (cv$Pair (cv_x64_bop (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                            (cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                     (cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                   (cv$Num 0))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                   (let
                                      cv0 =
                                        cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                    in
                                      cv$Pair
                                        (cv_if
                                           (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 3))
                                              (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) (cv$Num 0))
                                           (cv$Pair (cv$Num 18) (cv$Pair (cv$Num 16) cv0))
                                           (cv$Pair (cv$Num 1) (cv$Pair (cv_x64_bop (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv0))) (cv$Num 0))
                                   (cv$Num 0))) (cv$Num 0)))))
                 (let
                    cv0 = cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd cv_v)));
                    cv1 =
                      cv_if
                        (cv_eq
                           (cv_mod (cv_div (cv_mod cv0 (cv_exp (cv$Num 2) (cv_min (cv$Num 64) (cv$Num 64)))) (cv_exp (cv$Num 2) (cv$Num 31)))
                              (cv$Num 8589934592)) (cv$Num 0)) (cv$Num 1) (cv$Num 2)
                  in
                    cv_if (cv_eq cv0 (cv$Num 0))
                      (cv$Pair
                         (cv$Pair (cv$Num 1)
                            (cv$Pair (cv$Num 6)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv$Num 2)
                                     (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                                        (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v))))))))) (cv$Num 0))
                      (cv$Pair
                         (cv$Pair (cv$Num 18)
                            (cv$Pair (cv$Num 16)
                               (cv$Pair cv1
                                  (cv$Pair (cv$Num 1) (cv$Pair (cv$Pair (cv$Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v))))) cv0)))))
                         (cv$Num 0))))) (cv$Pair (cv$Pair (cv$Num 22) (cv$Num 1)) (cv$Num 0))) (cv$Num 0))) -/
def cv_x64_ast (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Pair
          (cv.Pair
            (cv.Num 14)
            (cv.Pair
              (cv.Num 2)
              (cv.Pair
                (cv.Num 0)
                (cv.Pair
                  (cv_total_num2Zreg (cv_fst (cv_snd cv_v)))
                  (cv.Pair
                    (cv.Num 0)
                    (cv.Pair
                      (cv.Num 0)
                      (cv.Pair
                        (cv.Num 2)
                        (cv_word_sub
                          (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd cv_v)))
                          (cv.Num 7)
                          (cv.Num 18446744073709551616)))))))))
          (cv.Num 0))
        (cv.Pair (cv.Pair (cv.Num 13) (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_snd cv_v)))) (cv.Num 0)))
      (cv.Num 0))
    (cv_if
      (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
          (let cv1 := cv_if
              (cv_if
                (cv_sub (cv.Num 1) (cv_is_test (cv_fst (cv_snd cv_v))))
                (cv_if
                  (cv_sub
                    (cv.Num 1)
                    (cv_prim.cv_word_lt
                      (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Num 18446744073709551488)
                      (cv_div
                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Num 9223372036854775808))
                      (cv.Num 1)))
                  (cv_sub
                    (cv.Num 1)
                    (cv_prim.cv_word_lt
                      (cv.Num 127)
                      (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Num 0)
                      (cv_div
                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Num 9223372036854775808))))
                  (cv.Num 0))
                (cv.Num 0))
              (cv.Num 10)
              (cv_if (cv_sub (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 0)) (cv.Num 13) (cv.Num 12))
           cv.Pair
             (cv.Pair
               (cv.Num 1)
               (cv.Pair
                 (cv_if (cv_is_test (cv_fst (cv_snd cv_v))) (cv.Num 14) (cv.Num 7))
                 (cv.Pair
                   (cv.Num 2)
                   (cv.Pair
                     (cv.Num 1)
                     (cv.Pair
                       (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                       (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))
             (cv.Pair
               (cv.Pair
                 (cv.Num 12)
                 (cv.Pair
                   (cv_x64_cmp (cv_fst (cv_snd cv_v)))
                   (cv_word_sub
                     (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                     cv1
                     (cv.Num 18446744073709551616))))
               (cv.Num 0)))
          (cv_if
            (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
            (cv.Pair
              (cv.Pair
                (cv.Num 1)
                (cv.Pair
                  (cv_if (cv_is_test (cv_fst (cv_snd cv_v))) (cv.Num 14) (cv.Num 7))
                  (cv.Pair
                    (cv.Num 2)
                    (cv.Pair
                      (cv.Num 2)
                      (cv.Pair
                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                        (cv_total_num2Zreg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))
              (cv.Pair
                (cv.Pair
                  (cv.Num 12)
                  (cv.Pair
                    (cv_x64_cmp (cv_fst (cv_snd cv_v)))
                    (cv_word_sub
                      (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Num 9)
                      (cv.Num 18446744073709551616))))
                (cv.Num 0)))
            (cv.Num 0)))
        (cv.Pair
          (cv.Pair
            (cv.Num 12)
            (cv.Pair
              (cv.Num 16)
              (cv_word_sub (backend_word_cv.cv_integer_word_i2w' (cv_snd cv_v)) (cv.Num 5) (cv.Num 18446744073709551616))))
          (cv.Num 0)))
      (cv_if
        (cv_ispair cv_v)
        (cv_if
          (cv_ispair (cv_snd cv_v))
          (cv_if
            (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
            (cv_if
              (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
              (cv_if
                (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_if
                  (cv_lt (cv.Num 11) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 13) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 14) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 6)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))))))
                        (cv.Num 0))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 8)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv.Num 25)
                              (cv.Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)) (cv.Num 12))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 31)
                                (cv.Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)) (cv.Num 12))))
                            (cv.Num 0)))))
                    (cv_if
                      (cv_lt (cv.Num 12) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 23)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                  (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                        (cv.Num 0))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 23)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))
                                  (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        (cv.Num 0))))
                  (cv_if
                    (cv_lt (cv.Num 9) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 10) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 20)
                            (cv.Pair
                              (cv.Pair (cv.Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))))))
                        (cv.Num 0))
                      (cv.Pair (cv.Pair (cv.Num 22) (cv.Num 1)) (cv.Num 0)))
                    (cv_if
                      (cv_lt (cv.Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 41)
                            (cv.Pair
                              (cv.Num 3)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8)))))))
                        (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 41)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8)))))))
                        (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                (cv_if
                  (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 41)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8)))))))
                        (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 41)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8)))))))
                        (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                    (cv_if
                      (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 37)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))))))
                        (cv_x64_fix_nan_ast (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 24)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv.Num 27)
                              (cv.Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)) (cv.Num 63))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 43)
                                (cv.Pair
                                  (cv.Num 3)
                                  (cv.Pair
                                    (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                    (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)))))))
                            (cv.Num 0))))))
                  (cv_if
                    (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 24)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv.Num 33)
                              (cv.Pair (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)) (cv.Num 1))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 43)
                                (cv.Pair
                                  (cv.Num 0)
                                  (cv.Pair
                                    (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8))
                                    (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 8)))))))
                            (cv.Num 0))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 4)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 18)
                            (cv.Pair
                              (cv.Num 16)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 10) (cv.Num 4)))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 26)
                                (cv.Pair
                                  (cv.Num 4)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                              (cv.Num 0))))))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 4)
                            (cv.Pair
                              (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))
                              (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 18)
                            (cv.Pair
                              (cv.Num 16)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 10) (cv.Num 4)))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 26)
                                (cv.Pair
                                  (cv.Num 6)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                              (cv.Num 0)))))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd cv_v)))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv.Num 4)
                              (cv.Pair
                                (cv_mod (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))
                                (cv.Pair (cv.Num 1) (cv_mod (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 8))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 18)
                              (cv.Pair
                                (cv.Num 16)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair (cv.Num 12) (cv.Pair (cv.Num 10) (cv.Num 4)))
                              (cv.Pair
                                (cv.Pair
                                  (cv.Num 26)
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv.Num 1)
                                      (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                (cv.Num 0)))))
                        (cv.Num 0))))))
              (cv_if
                (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_if
                  (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv_if
                    (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Pair (cv.Num 3) (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv.Num 0))
                      (cv.Num 0))))
                (cv_if
                  (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 20)
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                              (cv.Num 2))))
                        (cv.Num 0))
                      (cv.Num 0)))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 20)
                          (cv.Pair
                            (cv.Pair (cv.Num 3) (cv.Num 1))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                              (cv.Num 2))))
                        (cv.Num 0))
                      (cv.Num 0))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                        (backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                        (cv.Num 0))
                      (cv.Num 0))))))
            (cv_if
              (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
              (cv_if
                (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                (cv_if
                  (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv.Num 2))) (cv_total_num2Zreg (cv.Num 0)))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv.Num 15)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair (cv.Num 1) (cv.Pair (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv.Num 2))) (cv.Num 63))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 8)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                            (cv.Num 0))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 10)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 26)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv_sub (cv.Num 1) (cv_lt (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 4)))
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 20)
                              (cv.Pair
                                (cv.Pair (cv.Num 3) (cv.Num 1))
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                      (cv.Pair
                                        (cv.Num 1)
                                        (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                                  (cv_if
                                    (cv_sub (cv.Num 4) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                    (cv.Num 1)
                                    (cv.Num 2)))))
                            (cv.Num 0)))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Num 5)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 26)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          (cv.Num 0)))))
                  (cv_if
                    (cv_lt (cv.Num 5) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 18)
                          (cv.Pair
                            (cv.Num 16)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                  (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 26)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                          (cv.Num 0))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv.Num 7)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv.Num 1))))))
                      (cv.Pair
                        (cv.Num 5)
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 18)
                              (cv.Pair
                                (cv.Num 16)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair
                                        (cv.Num 1)
                                        (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                      (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 26)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair
                                      (cv.Num 1)
                                      (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                              (cv.Num 0))))))))
                (cv_if
                  (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv_if
                    (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 7)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 1)
                              (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                        (cv.Num 0))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 21)
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                        (cv.Num 0)))
                    (cv.Num 0))
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_x64_sh (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (backend_word_cv.cv_integer_word_i2w'
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                        (cv.Num 0))
                      (cv_if
                        (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_x64_sh (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                    (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                          (cv.Num 0))
                        (cv.Num 0)))
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd cv_v)))
                      (cv_if
                        (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                        (cv.Pair
                          (cv_if
                            (cv_if
                              (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 4))
                              (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv_int_neg (cv.Num 1)))
                              (cv.Num 0))
                            (cv.Pair
                              (cv.Num 17)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                            (cv.Pair
                              (cv.Num 1)
                              (cv.Pair
                                (cv_x64_bop (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 1)
                                    (cv.Pair
                                      (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                      (backend_word_cv.cv_integer_word_i2w'
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                          (cv.Num 0))
                        (cv_if
                          (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                          (let cv1 := cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv_total_num2Zreg (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                           cv.Pair
                             (cv_if
                               (cv_if
                                 (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 3))
                                 (cv_eq
                                   (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                 (cv.Num 0))
                               (cv.Pair (cv.Num 18) (cv.Pair (cv.Num 16) cv1))
                               (cv.Pair (cv.Num 1) (cv.Pair (cv_x64_bop (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv1)))
                             (cv.Num 0))
                          (cv.Num 0)))
                      (cv.Num 0)))))
              (let cv1 := backend_word_cv.cv_integer_word_i2w' (cv_snd (cv_snd (cv_snd cv_v)))
               let cv2 := cv_if
                   (cv_eq
                     (cv_mod
                       (cv_div (cv_mod cv1 (cv_exp (cv.Num 2) (cv_min (cv.Num 64) (cv.Num 64)))) (cv_exp (cv.Num 2) (cv.Num 31)))
                       (cv.Num 8589934592))
                     (cv.Num 0))
                   (cv.Num 1)
                   (cv.Num 2)
               cv_if
                 (cv_eq cv1 (cv.Num 0))
                 (cv.Pair
                   (cv.Pair
                     (cv.Num 1)
                     (cv.Pair
                       (cv.Num 6)
                       (cv.Pair
                         (cv.Num 1)
                         (cv.Pair
                           (cv.Num 2)
                           (cv.Pair
                             (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))
                             (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v)))))))))
                   (cv.Num 0))
                 (cv.Pair
                   (cv.Pair
                     (cv.Num 18)
                     (cv.Pair
                       (cv.Num 16)
                       (cv.Pair
                         cv2
                         (cv.Pair
                           (cv.Num 1)
                           (cv.Pair (cv.Pair (cv.Num 1) (cv_total_num2Zreg (cv_fst (cv_snd (cv_snd cv_v))))) cv1)))))
                   (cv.Num 0)))))
          (cv.Pair (cv.Pair (cv.Num 22) (cv.Num 1)) (cv.Num 0)))
        (cv.Num 0)))

/- HOL4: cv_x64_enc cv_i =
(let
   cv0 = cv_FLAT (cv_MAP_x64_encode_x64_ast (cv_x64_ast cv_i))
 in
   cv_if (cv_ispair cv0) (cv$Pair (cv_fst cv0) (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv$Num 0))) -/
def cv_x64_enc (cv_i : cv) : cv :=
  let cv1 := cv_FLAT (cv_MAP_x64_encode_x64_ast (cv_x64_ast cv_i))
  cv_if (cv_ispair cv1) (cv.Pair (cv_fst cv1) (cv_snd cv1)) (cv.Pair (cv.Num 0) (cv.Num 0))

/- HOL4: cv_enc_lines_again_x64 cv_labs cv_ffis cv_pos cv_v0 cv_v =
cv_if (cv_ispair cv_v0)
  (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_v0)))
     (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_v0)))
        (cv_if (cv_ispair cv_v)
           (let
              cv0 = cv_lab_to_target_get_jump_offset (cv_fst (cv_snd (cv_fst cv_v0))) cv_ffis cv_labs cv_pos
            in
              cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) cv0)
                (cv_enc_lines_again_x64 cv_labs cv_ffis (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))) (cv_snd cv_v0)
                   (cv$Pair
                      (cv$Pair
                         (cv$Pair (cv$Num 2)
                            (cv$Pair (cv_fst (cv_snd (cv_fst cv_v0)))
                               (cv$Pair cv0
                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))))))
                         (cv_fst cv_v)) (cv_snd cv_v)))
                (let
                   cv1 = cv_x64_enc (cv_lab_to_target_lab_inst cv0 (cv_fst (cv_snd (cv_fst cv_v0))));
                   cv2 = cv_max (cv_LENGTH cv1) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))
                 in
                   cv_enc_lines_again_x64 cv_labs cv_ffis (cv_add cv_pos cv2) (cv_snd cv_v0)
                     (cv$Pair (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd (cv_fst cv_v0))) (cv$Pair cv0 (cv$Pair cv1 cv2)))) (cv_fst cv_v))
                        (cv_if (cv_snd cv_v) (cv_eq cv2 (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))) (cv$Num 0))))) (cv$Num 0))
        (cv_if (cv_ispair cv_v)
           (cv_enc_lines_again_x64 cv_labs cv_ffis (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))) (cv_snd cv_v0)
              (cv$Pair
                 (cv$Pair
                    (cv$Pair (cv$Num 1)
                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v0)))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))))) (cv_fst cv_v)) (cv_snd cv_v)))
           (cv$Num 0)))
     (cv_if (cv_ispair (cv_fst cv_v0))
        (cv_if (cv_ispair cv_v)
           (cv_enc_lines_again_x64 cv_labs cv_ffis (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))) (cv_snd cv_v0)
              (cv$Pair
                 (cv$Pair
                    (cv$Pair (cv$Num 0)
                       (cv$Pair (cv_fst (cv_snd (cv_fst cv_v0)))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))))) (cv_fst cv_v)) (cv_snd cv_v)))
           (cv$Num 0)) (cv$Num 0))) (cv_if (cv_ispair cv_v) (cv$Pair (cv_REVERSE (cv_fst cv_v)) (cv$Pair cv_pos (cv_snd cv_v))) (cv$Num 0)) -/
def cv_enc_lines_again_x64 (cv_labs cv_ffis cv_pos cv_v0 cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v0) then
    if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_v0))) then
      if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_v0))) then
        if h : c2b (cv_ispair cv_v) then
          let cv5 := backend_cv.cv_lab_to_target_get_jump_offset (cv_fst (cv_snd (cv_fst cv_v0))) cv_ffis cv_labs cv_pos
          if h : c2b (cv_eq (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) cv5) then
            cv_enc_lines_again_x64
              cv_labs
              cv_ffis
              (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0))))))
              (cv_snd cv_v0)
              (cv.Pair
                (cv.Pair
                  (cv.Pair
                    (cv.Num 2)
                    (cv.Pair
                      (cv_fst (cv_snd (cv_fst cv_v0)))
                      (cv.Pair
                        cv5
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))))))
                  (cv_fst cv_v))
                (cv_snd cv_v))
          else
            let cv6 := cv_x64_enc (backend_cv.cv_lab_to_target_lab_inst cv5 (cv_fst (cv_snd (cv_fst cv_v0))))
            let cv7 := cv_max (cv_LENGTH cv6) (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))
            cv_enc_lines_again_x64
              cv_labs
              cv_ffis
              (cv_add cv_pos cv7)
              (cv_snd cv_v0)
              (cv.Pair
                (cv.Pair
                  (cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd (cv_fst cv_v0))) (cv.Pair cv5 (cv.Pair cv6 cv7))))
                  (cv_fst cv_v))
                (cv_if (cv_snd cv_v) (cv_eq cv7 (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))) (cv.Num 0)))
        else
          cv.Num 0
      else
        if h : c2b (cv_ispair cv_v) then
          cv_enc_lines_again_x64
            cv_labs
            cv_ffis
            (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))
            (cv_snd cv_v0)
            (cv.Pair
              (cv.Pair
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv_fst (cv_snd (cv_fst cv_v0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))))
                (cv_fst cv_v))
              (cv_snd cv_v))
        else
          cv.Num 0
    else
      if h : c2b (cv_ispair (cv_fst cv_v0)) then
        if h : c2b (cv_ispair cv_v) then
          cv_enc_lines_again_x64
            cv_labs
            cv_ffis
            (cv_add cv_pos (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))
            (cv_snd cv_v0)
            (cv.Pair
              (cv.Pair
                (cv.Pair
                  (cv.Num 0)
                  (cv.Pair
                    (cv_fst (cv_snd (cv_fst cv_v0)))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v0)))) (cv_snd (cv_snd (cv_snd (cv_fst cv_v0)))))))
                (cv_fst cv_v))
              (cv_snd cv_v))
        else
          cv.Num 0
      else
        cv.Num 0
  else
    cv_if (cv_ispair cv_v) (cv.Pair (cv_REVERSE (cv_fst cv_v)) (cv.Pair cv_pos (cv_snd cv_v))) (cv.Num 0)
termination_by sizeOf cv_v0
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_enc_secs_again_x64 cv_pos cv_labs cv_ffis cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_fst cv_v))
     (let
        cv0 = cv_enc_lines_again_x64 cv_labs cv_ffis cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv$Pair (cv$Num 0) (cv$Num 1))
      in
        cv_if (cv_ispair cv0)
          (cv_if (cv_ispair (cv_snd cv0))
             (let
                cv1 = cv_enc_secs_again_x64 (cv_fst (cv_snd cv0)) cv_labs cv_ffis (cv_snd cv_v)
              in
                cv_if (cv_ispair cv1)
                  (cv$Pair (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd (cv_fst cv_v))))) (cv_fst cv1))
                     (cv_if (cv_snd (cv_snd cv0)) (cv_snd cv1) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
  (cv$Pair (cv$Num 0) (cv$Num 1)) -/
def cv_enc_secs_again_x64 (cv_pos cv_labs cv_ffis cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_ispair (cv_fst cv_v)) then
      let cv4 := cv_enc_lines_again_x64 cv_labs cv_ffis cv_pos (cv_fst (cv_snd (cv_fst cv_v))) (cv.Pair (cv.Num 0) (cv.Num 1))
      if h : c2b (cv_ispair cv4) then
        if h : c2b (cv_ispair (cv_snd cv4)) then
          let cv5 := cv_enc_secs_again_x64 (cv_fst (cv_snd cv4)) cv_labs cv_ffis (cv_snd cv_v)
          cv_if
            (cv_ispair cv5)
            (cv.Pair
              (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v)) (cv.Pair (cv_fst cv4) (cv_snd (cv_snd (cv_fst cv_v))))) (cv_fst cv5))
              (cv_if (cv_snd (cv_snd cv4)) (cv_snd cv5) (cv.Num 0)))
            (cv.Num 0)
        else
          cv.Num 0
      else
        cv.Num 0
    else
      cv.Num 0
  else
    cv.Pair (cv.Num 0) (cv.Num 1)
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_remove_labels_loop_x64 cv_clock cv_pos cv_init_labs cv_ffis cv_sec_list =
(let
   cv0 = cv_lab_to_target_compute_labels_alt cv_pos cv_sec_list cv_init_labs;
   cv1 = cv_enc_secs_again_x64 cv_pos cv0 cv_ffis cv_sec_list
 in
   cv_if (cv_ispair cv1)
     (cv_if (cv_snd cv1)
        (let
           cv2 = cv_lab_to_target_upd_lab_len cv_pos (cv_fst cv1);
           cv3 = cv_lab_to_target_compute_labels_alt cv_pos cv2 cv_init_labs;
           cv4 = cv_enc_secs_again_x64 cv_pos cv3 cv_ffis cv2
         in
           cv_if (cv_ispair cv4)
             (let
                cv5 = cv_lab_to_target_pad_code (cv_x64_enc (cv$Pair (cv$Num 0) (cv$Num 0))) (cv_fst cv4)
              in
                cv_if
                  (cv_if (cv_snd cv4) (cv_if (cv_EVERY_sec_ok_light_x64 cv5) (cv_lab_to_target_zero_labs_acc_exist cv3 cv5) (cv$Num 0)) (cv$Num 0))
                  (cv$Pair (cv$Num 1) (cv$Pair cv5 cv3)) (cv$Num 0)) (cv$Num 0))
        (cv_if (cv_sub cv_clock (cv$Num 0)) (cv_remove_labels_loop_x64 (cv_sub cv_clock (cv$Num 1)) cv_pos cv_init_labs cv_ffis (cv_fst cv1))
           (cv$Num 0))) (cv$Num 0)) -/
def cv_remove_labels_loop_x64 (cv_clock cv_pos cv_init_labs cv_ffis cv_sec_list : cv) : cv :=
  let cv5 := backend_cv.cv_lab_to_target_compute_labels_alt cv_pos cv_sec_list cv_init_labs
  let cv6 := cv_enc_secs_again_x64 cv_pos cv5 cv_ffis cv_sec_list
  if h : c2b (cv_ispair cv6) then
    if h : c2b (cv_snd cv6) then
      let cv7 := backend_cv.cv_lab_to_target_upd_lab_len cv_pos (cv_fst cv6)
      let cv8 := backend_cv.cv_lab_to_target_compute_labels_alt cv_pos cv7 cv_init_labs
      let cv9 := cv_enc_secs_again_x64 cv_pos cv8 cv_ffis cv7
      cv_if
        (cv_ispair cv9)
        (let cv10 := backend_cv.cv_lab_to_target_pad_code (cv_x64_enc (cv.Pair (cv.Num 0) (cv.Num 0))) (cv_fst cv9)
         cv_if
           (cv_if
             (cv_snd cv9)
             (cv_if (cv_EVERY_sec_ok_light_x64 cv10) (backend_cv.cv_lab_to_target_zero_labs_acc_exist cv8 cv10) (cv.Num 0))
             (cv.Num 0))
           (cv.Pair (cv.Num 1) (cv.Pair cv10 cv8))
           (cv.Num 0))
        (cv.Num 0)
    else
      if h : c2b (cv_sub cv_clock (cv.Num 0)) then
        cv_remove_labels_loop_x64 (cv_sub cv_clock (cv.Num 1)) cv_pos cv_init_labs cv_ffis (cv_fst cv6)
      else
        cv.Num 0
  else
    cv.Num 0
termination_by sizeOf cv_clock
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_enc_line_x64 cv_skip_len cv_v =
cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
     (let
        cv0 = cv_x64_enc (cv_lab_to_target_lab_inst (cv$Num 0) (cv_fst (cv_snd cv_v)))
      in
        cv$Pair (cv$Num 2) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv_LENGTH cv0)))))
     (let
        cv0 =
          cv_x64_enc
            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
               (cv$Pair (cv$Num 0)
                  (cv$Pair (cv$Num 3)
                     (cv$Pair (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                        (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))
               (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv_snd (cv_fst (cv_snd cv_v))) (cv$Num 0)))
      in
        cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv0 (cv_LENGTH cv0)))))
  (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) cv_skip_len))) (cv$Num 0)) -/
def cv_enc_line_x64 (cv_skip_len cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 0) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 1) (cv_fst cv_v))
      (let cv2 := cv_x64_enc (backend_cv.cv_lab_to_target_lab_inst (cv.Num 0) (cv_fst (cv_snd cv_v)))
       cv.Pair (cv.Num 2) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 0) (cv.Pair cv2 (cv_LENGTH cv2)))))
      (let cv2 := cv_x64_enc
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd cv_v))))
            (cv.Pair
              (cv.Num 0)
              (cv.Pair
                (cv.Num 3)
                (cv.Pair
                  (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                  (cv.Pair (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))
            (cv_if (cv_ispair (cv_fst (cv_snd cv_v))) (cv_snd (cv_fst (cv_snd cv_v))) (cv.Num 0)))
       cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv2 (cv_LENGTH cv2)))))
    (cv_if
      (cv_ispair cv_v)
      (cv.Pair (cv.Num 0) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) cv_skip_len)))
      (cv.Num 0))

/- HOL4: cv_MAP_enc_line_x64 cv_x_v cv_y_skip_len =
cv_if (cv_ispair cv_x_v) (cv$Pair (cv_enc_line_x64 cv_y_skip_len (cv_fst cv_x_v)) (cv_MAP_enc_line_x64 (cv_snd cv_x_v) cv_y_skip_len)) (cv$Num 0) -/
def cv_MAP_enc_line_x64 (cv_x_v cv_y_skip_len : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    cv.Pair (cv_enc_line_x64 cv_y_skip_len (cv_fst cv_x_v)) (cv_MAP_enc_line_x64 (cv_snd cv_x_v) cv_y_skip_len)
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_enc_sec_x64 cv_skip_len cv_v =
cv_if (cv_ispair cv_v) (cv$Pair (cv_fst cv_v) (cv$Pair (cv_MAP_enc_line_x64 (cv_fst (cv_snd cv_v)) cv_skip_len) (cv_snd (cv_snd cv_v)))) (cv$Num 0) -/
def cv_enc_sec_x64 (cv_skip_len cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv.Pair (cv_fst cv_v) (cv.Pair (cv_MAP_enc_line_x64 (cv_fst (cv_snd cv_v)) cv_skip_len) (cv_snd (cv_snd cv_v))))
    (cv.Num 0)

/- HOL4: cv_MAP_enc_sec_x64 cv_x_v cv_y_v =
cv_if (cv_ispair cv_x_v) (cv$Pair (cv_enc_sec_x64 cv_y_v (cv_fst cv_x_v)) (cv_MAP_enc_sec_x64 (cv_snd cv_x_v) cv_y_v)) (cv$Num 0) -/
def cv_MAP_enc_sec_x64 (cv_x_v cv_y_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    cv.Pair (cv_enc_sec_x64 cv_y_v (cv_fst cv_x_v)) (cv_MAP_enc_sec_x64 (cv_snd cv_x_v) cv_y_v)
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_enc_sec_list_x64 cv_xs = (let cv0 = cv_LENGTH (cv_x64_enc (cv$Pair (cv$Num 0) (cv$Num 0))) in cv_MAP_enc_sec_x64 cv_xs cv0) -/
def cv_enc_sec_list_x64 (cv_xs : cv) : cv :=
  let cv1 := (cv_LENGTH (cv_x64_enc (cv.Pair (cv.Num 0) (cv.Num 0)))); (cv_MAP_enc_sec_x64 cv_xs cv1)

/- HOL4: cv_remove_labels_x64 cv_init_clock cv_pos cv_labs cv_ffis cv_sec_list =
cv_remove_labels_loop_x64 cv_init_clock cv_pos cv_labs cv_ffis (cv_enc_sec_list_x64 cv_sec_list) -/
def cv_remove_labels_x64 (cv_init_clock cv_pos cv_labs cv_ffis cv_sec_list : cv) : cv :=
  cv_remove_labels_loop_x64 cv_init_clock cv_pos cv_labs cv_ffis (cv_enc_sec_list_x64 cv_sec_list)

/- HOL4: cv_EVERY_lam_IN_LIST_TO_SET cv_x_v cv_y_l2 =
cv_if (cv_ispair cv_x_v) (cv_if (cv_list_mem (cv_fst cv_x_v) cv_y_l2) (cv_EVERY_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_l2) (cv$Num 0)) (cv$Num 1) -/
def cv_EVERY_lam_IN_LIST_TO_SET (cv_x_v cv_y_l2 : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    if h : c2b (cv_list_mem (cv_fst cv_x_v) cv_y_l2) then (cv_EVERY_lam_IN_LIST_TO_SET (cv_snd cv_x_v) cv_y_l2) else (cv.Num 0)
  else
    cv.Num 1
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_list_subset cv_l1 cv_l2 = cv_EVERY_lam_IN_LIST_TO_SET cv_l1 cv_l2 -/
def cv_list_subset (cv_l1 cv_l2 : cv) : cv :=
  cv_EVERY_lam_IN_LIST_TO_SET cv_l1 cv_l2

/- HOL4: cv_compile_lab_x64 cv_c cv_sec_list =
(let
   cv0 = cv_lab_to_target_find_ffi_names cv_sec_list;
   cv1 =
     (let
        cv1 = cv_lab_to_target_recordtype.config.seldef.ffi_names cv_c
      in
        cv_if (cv_ispair cv1) (cv$Pair (cv_snd cv1) (cv_list_subset cv0 (cv_snd cv1))) (cv$Pair cv0 (cv$Num 1)))
 in
   cv_if (cv_ispair cv1)
     (cv_if (cv_snd cv1)
        (let
           cv2 =
             cv_remove_labels_x64 (cv_lab_to_target_recordtype.config.seldef.init_clock cv_c) (cv_lab_to_target_recordtype.config.seldef.pos cv_c)
               (cv_lab_to_target_recordtype.config.seldef.labels cv_c) (cv_fst cv1) cv_sec_list
         in
           cv_if (cv_ispair cv2)
             (cv_if (cv_ispair (cv_snd cv2))
                (let
                   cv3 = cv_lab_to_target_prog_to_bytes (cv_fst (cv_snd cv2));
                   cv4 =
                     cv_lab_to_target_get_shmem_info (cv_fst (cv_snd cv2)) (cv_lab_to_target_recordtype.config.seldef.pos cv_c) (cv$Num 0) (cv$Num 0)
                 in
                   cv_if (cv_ispair cv4)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair cv3
                           (cv_if (cv_ispair cv_c)
                              (cv$Pair (cv_snd (cv_snd cv2))
                                 (cv$Pair
                                    (cv_get_symbols
                                       (cv_lab_to_target_recordtype.config.seldef.pos
                                          (cv$Pair (cv_fst cv_c)
                                             (cv$Pair (cv_fst (cv_snd cv_c))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                                            (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))) (cv_fst (cv_snd cv2)))
                                    (cv$Pair
                                       (cv_add (cv_LENGTH cv3)
                                          (cv_lab_to_target_recordtype.config.seldef.pos
                                             (cv$Pair (cv_fst cv_c)
                                                (cv$Pair (cv_fst (cv_snd cv_c))
                                                   (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                          (cv$Pair (cv$Pair (cv$Num 1) (cv_APPEND (cv_fst cv1) (cv_fst cv4)))
                                             (cv$Pair (cv_snd cv4) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))))) (cv$Num 0))))
                     (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_compile_lab_x64 (cv_c cv_sec_list : cv) : cv :=
  let cv2 := backend_cv.cv_lab_to_target_find_ffi_names cv_sec_list
  let cv3 := let cv3 := backend_cv.cv_lab_to_target_recordtype.config.seldef.ffi_names cv_c
    cv_if (cv_ispair cv3) (cv.Pair (cv_snd cv3) (cv_list_subset cv2 (cv_snd cv3))) (cv.Pair cv2 (cv.Num 1))
  cv_if
    (cv_ispair cv3)
    (cv_if
      (cv_snd cv3)
      (let cv4 := cv_remove_labels_x64
          (backend_cv.cv_lab_to_target_recordtype.config.seldef.init_clock cv_c)
          (backend_cv.cv_lab_to_target_recordtype.config.seldef.pos cv_c)
          (backend_cv.cv_lab_to_target_recordtype.config.seldef.labels cv_c)
          (cv_fst cv3)
          cv_sec_list
       cv_if
         (cv_ispair cv4)
         (cv_if
           (cv_ispair (cv_snd cv4))
           (let cv5 := backend_cv.cv_lab_to_target_prog_to_bytes (cv_fst (cv_snd cv4))
            let cv6 := backend_cv.cv_lab_to_target_get_shmem_info
                (cv_fst (cv_snd cv4))
                (backend_cv.cv_lab_to_target_recordtype.config.seldef.pos cv_c)
                (cv.Num 0)
                (cv.Num 0)
            cv_if
              (cv_ispair cv6)
              (cv.Pair
                (cv.Num 1)
                (cv.Pair
                  cv5
                  (cv_if
                    (cv_ispair cv_c)
                    (cv.Pair
                      (cv_snd (cv_snd cv4))
                      (cv.Pair
                        (cv_get_symbols
                          (backend_cv.cv_lab_to_target_recordtype.config.seldef.pos
                            (cv.Pair
                              (cv_fst cv_c)
                              (cv.Pair
                                (cv_fst (cv_snd cv_c))
                                (cv.Pair
                                  (cv_fst (cv_snd (cv_snd cv_c)))
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                      (cv.Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))))))
                          (cv_fst (cv_snd cv4)))
                        (cv.Pair
                          (cv_add
                            (cv_LENGTH cv5)
                            (backend_cv.cv_lab_to_target_recordtype.config.seldef.pos
                              (cv.Pair
                                (cv_fst cv_c)
                                (cv.Pair
                                  (cv_fst (cv_snd cv_c))
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd cv_c)))
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                                      (cv.Pair
                                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                        (cv.Pair
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                            (cv.Pair
                              (cv.Pair (cv.Num 1) (cv_APPEND (cv_fst cv3) (cv_fst cv6)))
                              (cv.Pair (cv_snd cv6) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))
                    (cv.Num 0))))
              (cv.Num 0))
           (cv.Num 0))
         (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_lab_to_target_x64 cv_c cv_sec_list = cv_compile_lab_x64 cv_c (cv_lab_filter_filter_skip cv_sec_list) -/
def cv_lab_to_target_x64 (cv_c cv_sec_list : cv) : cv :=
  cv_compile_lab_x64 cv_c (backend_cv.cv_lab_filter_filter_skip cv_sec_list)

/- HOL4: cv_from_lab_x64 cv_c cv_p cv_bm =
cv_backend_asm_attach_bitmaps cv_c cv_bm (cv_lab_to_target_x64 (cv_backend_recordtype.config.seldef.lab_conf cv_c) cv_p) -/
def cv_from_lab_x64 (cv_c cv_p cv_bm : cv) : cv :=
  backend_cv.cv_backend_asm_attach_bitmaps
    cv_c
    cv_bm
    (cv_lab_to_target_x64 (backend_cv.cv_backend_recordtype.config.seldef.lab_conf cv_c) cv_p)

/- HOL4: cv_from_stack_x64 cv_c cv_p cv_bm =
(let
   cv0 =
     cv_stack_to_lab_compile (cv_arch_wordsize (cv$Num 5)) (cv_backend_recordtype.config.seldef.stack_conf cv_c)
       (cv_backend_recordtype.config.seldef.data_conf cv_c)
       (cv_sub
          (cv_mul (cv$Num 2)
             (cv_min
                (cv_div (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))))
                   (cv_exp (cv$Num 2) (cv_data_to_word_shift_length (cv_backend_recordtype.config.seldef.data_conf cv_c))))
                (cv_div (cv_exp (cv$Num 2) (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))))
                   (cv_exp (cv$Num 2)
                      (cv_add (cv_if (cv_eq (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv$Num 32)) (cv$Num 2) (cv$Num 3)) (cv$Num 1))))))
          (cv$Num 1)) (cv$Num 11) (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647)) cv_p
 in
   cv_from_lab_x64 cv_c cv0 cv_bm) -/
def cv_from_stack_x64 (cv_c cv_p cv_bm : cv) : cv :=
  let cv3 := backend_word_cv.cv_stack_to_lab_compile
      (cv_arch_wordsize (cv.Num 5))
      (backend_cv.cv_backend_recordtype.config.seldef.stack_conf cv_c)
      (backend_cv.cv_backend_recordtype.config.seldef.data_conf cv_c)
      (cv_sub
        (cv_mul
          (cv.Num 2)
          (cv_min
            (cv_div
              (cv_exp (cv.Num 2) (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))))
              (cv_exp
                (cv.Num 2)
                (backend_cv.cv_data_to_word_shift_length (backend_cv.cv_backend_recordtype.config.seldef.data_conf cv_c))))
            (cv_div
              (cv_exp (cv.Num 2) (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))))
              (cv_exp
                (cv.Num 2)
                (cv_add
                  (cv_if
                    (cv_eq (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) (cv.Num 32))
                    (cv.Num 2)
                    (cv.Num 3))
                  (cv.Num 1))))))
        (cv.Num 1))
      (cv.Num 11)
      (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
      cv_p
  cv_from_lab_x64 cv_c cv3 cv_bm

/- HOL4: cv_MAP_UNCURRY_lam_lam_pair_CASE_ cv_x_v =
cv_if (cv_ispair cv_x_v)
  (cv$Pair
     (let
        cv0 = cv_fst (cv_fst cv_x_v)
      in
        cv_if (cv_ispair cv0) (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv_fst cv0) (cv_snd (cv_fst cv_x_v))) (cv$Num 0)) (cv$Num 0))
     (cv_MAP_UNCURRY_lam_lam_pair_CASE_ (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_UNCURRY_lam_lam_pair_CASE_ (cv_x_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    cv.Pair
      (let cv1 := cv_fst (cv_fst cv_x_v)
       cv_if
         (cv_ispair cv1)
         (cv_if (cv_ispair (cv_snd cv1)) (cv.Pair (cv_fst cv1) (cv_snd (cv_fst cv_x_v))) (cv.Num 0))
         (cv.Num 0))
      (cv_MAP_UNCURRY_lam_lam_pair_CASE_ (cv_snd cv_x_v))
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_wRegWrite1_lam_If_Equal_Reg_In cv_x_v cv_x_r cv_y_v4 cv_y_v3 cv_y_v2 cv_y_v1 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0)
          (cv$Pair (cv$Num 7)
             (cv$Pair (cv$Num 0)
                (cv$Pair cv_y_v1
                   (cv$Pair (cv$Pair (cv$Num 0) cv_y_v2)
                      (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair cv0 cv_y_v3)))
                         (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair cv0 cv_y_v4))))))))
          (cv$Pair (cv$Num 6)
             (cv$Pair
                (cv$Pair (cv$Num 7)
                   (cv$Pair (cv$Num 0)
                      (cv$Pair cv_y_v1
                         (cv$Pair (cv$Pair (cv$Num 0) cv_y_v2)
                            (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) cv_y_v3)))
                               (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) cv_y_v4))))))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_If_Equal_Reg_In (cv_x_v cv_x_r cv_y_v4 cv_y_v3 cv_y_v2 cv_y_v1 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv6 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv6)
         (cv.Pair
           (cv.Num 7)
           (cv.Pair
             (cv.Num 0)
             (cv.Pair
               cv_y_v1
               (cv.Pair
                 (cv.Pair (cv.Num 0) cv_y_v2)
                 (cv.Pair
                   (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair cv6 cv_y_v3)))
                   (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair cv6 cv_y_v4))))))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair
               (cv.Num 7)
               (cv.Pair
                 (cv.Num 0)
                 (cv.Pair
                   cv_y_v1
                   (cv.Pair
                     (cv.Pair (cv.Num 0) cv_y_v2)
                     (cv.Pair
                       (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) cv_y_v3)))
                       (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) cv_y_v4))))))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv6 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_ShMemOp_Load32_ cv_x_v cv_x_r cv_y_v1 cv_y_v2 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 3) (cv$Pair cv0 (cv$Pair cv_y_v2 cv_y_v1))))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 3) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 cv_y_v1))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_ShMemOp_Load32_ (cv_x_v cv_x_r cv_y_v1 cv_y_v2 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv4 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv4)
         (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 3) (cv.Pair cv4 (cv.Pair cv_y_v2 cv_y_v1))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 3) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 cv_y_v1))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv4 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_ShMemOp_Load16_ cv_x_v cv_x_r cv_y_v1 cv_y_v2 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 2) (cv$Pair cv0 (cv$Pair cv_y_v2 cv_y_v1))))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 cv_y_v1))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_ShMemOp_Load16_ (cv_x_v cv_x_r cv_y_v1 cv_y_v2 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv4 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv4)
         (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 2) (cv.Pair cv4 (cv.Pair cv_y_v2 cv_y_v1))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 cv_y_v1))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv4 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_ShMemOp_Load8_A cv_x_v cv_x_r cv_y_v1 cv_y_v2 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 1) (cv$Pair cv0 (cv$Pair cv_y_v2 cv_y_v1))))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 1) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 cv_y_v1))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_ShMemOp_Load8_A (cv_x_v cv_x_r cv_y_v1 cv_y_v2 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv4 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv4)
         (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 1) (cv.Pair cv4 (cv.Pair cv_y_v2 cv_y_v1))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 cv_y_v1))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv4 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_ShMemOp_Load_Ad cv_x_v cv_x_r cv_y_v1 cv_y_v2 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 0) (cv$Pair cv0 (cv$Pair cv_y_v2 cv_y_v1))))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 0) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v2 cv_y_v1))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_ShMemOp_Load_Ad (cv_x_v cv_x_r cv_y_v1 cv_y_v2 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv4 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv4)
         (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 0) (cv.Pair cv4 (cv.Pair cv_y_v2 cv_y_v1))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 0) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v2 cv_y_v1))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv4 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wShareInst cv_v1 cv_v cv_v0 cv_kf =
(let
   cv0 = cv$Pair cv_v1 cv_v0
 in
   cv_if (cv_ispair cv0)
     (cv_if (cv_lt (cv$Num 3) (cv_fst cv0))
        (cv_if (cv_lt (cv$Num 5) (cv_fst cv0))
           (cv_if (cv_lt (cv$Num 6) (cv_fst cv0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_word_to_stack_wReg2 cv_v cv_kf
                       in
                         cv_if (cv_ispair cv2)
                           (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv1) (cv_fst cv2))
                              (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 7) (cv$Pair (cv_snd cv2) (cv$Pair (cv_snd cv1) (cv_snd (cv_snd cv0)))))))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_word_to_stack_wReg2 cv_v cv_kf
                       in
                         cv_if (cv_ispair cv2)
                           (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv1) (cv_fst cv2))
                              (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 6) (cv$Pair (cv_snd cv2) (cv$Pair (cv_snd cv1) (cv_snd (cv_snd cv0)))))))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 4) (cv_fst cv0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_word_to_stack_wReg2 cv_v cv_kf
                       in
                         cv_if (cv_ispair cv2)
                           (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv1) (cv_fst cv2))
                              (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 5) (cv$Pair (cv_snd cv2) (cv$Pair (cv_snd cv1) (cv_snd (cv_snd cv0)))))))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (let
                         cv2 = cv_word_to_stack_wReg2 cv_v cv_kf
                       in
                         cv_if (cv_ispair cv2)
                           (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv1) (cv_fst cv2))
                              (cv$Pair (cv$Num 20) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd cv2) (cv$Pair (cv_snd cv1) (cv_snd (cv_snd cv0)))))))
                           (cv$Num 0)) (cv$Num 0)) (cv$Num 0))))
        (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
           (cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (cv_word_to_stack_wStackLoad (cv_fst cv1) (cv_wRegWrite1_lam_ShMemOp_Load32_ cv_kf cv_v (cv_snd (cv_snd cv0)) (cv_snd cv1)))
                      (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (cv_word_to_stack_wStackLoad (cv_fst cv1) (cv_wRegWrite1_lam_ShMemOp_Load16_ cv_kf cv_v (cv_snd (cv_snd cv0)) (cv_snd cv1)))
                      (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (cv_word_to_stack_wStackLoad (cv_fst cv1) (cv_wRegWrite1_lam_ShMemOp_Load8_A cv_kf cv_v (cv_snd (cv_snd cv0)) (cv_snd cv1)))
                      (cv$Num 0)) (cv$Num 0))
              (cv_if (cv_ispair (cv_snd cv0))
                 (let
                    cv1 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv0)) cv_kf
                  in
                    cv_if (cv_ispair cv1)
                      (cv_word_to_stack_wStackLoad (cv_fst cv1) (cv_wRegWrite1_lam_ShMemOp_Load_Ad cv_kf cv_v (cv_snd (cv_snd cv0)) (cv_snd cv1)))
                      (cv$Num 0)) (cv$Num 0))))) (cv$Num 0)) -/
def cv_wShareInst (cv_v1 cv_v cv_v0 cv_kf : cv) : cv :=
  let cv4 := cv.Pair cv_v1 cv_v0
  cv_if
    (cv_ispair cv4)
    (cv_if
      (cv_lt (cv.Num 3) (cv_fst cv4))
      (cv_if
        (cv_lt (cv.Num 5) (cv_fst cv4))
        (cv_if
          (cv_lt (cv.Num 6) (cv_fst cv4))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (let cv6 := backend_word_cv.cv_word_to_stack_wReg2 cv_v cv_kf
                cv_if
                  (cv_ispair cv6)
                  (backend_word_cv.cv_word_to_stack_wStackLoad
                    (cv_APPEND (cv_fst cv5) (cv_fst cv6))
                    (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 7) (cv.Pair (cv_snd cv6) (cv.Pair (cv_snd cv5) (cv_snd (cv_snd cv4)))))))
                  (cv.Num 0))
               (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (let cv6 := backend_word_cv.cv_word_to_stack_wReg2 cv_v cv_kf
                cv_if
                  (cv_ispair cv6)
                  (backend_word_cv.cv_word_to_stack_wStackLoad
                    (cv_APPEND (cv_fst cv5) (cv_fst cv6))
                    (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 6) (cv.Pair (cv_snd cv6) (cv.Pair (cv_snd cv5) (cv_snd (cv_snd cv4)))))))
                  (cv.Num 0))
               (cv.Num 0))
            (cv.Num 0)))
        (cv_if
          (cv_lt (cv.Num 4) (cv_fst cv4))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (let cv6 := backend_word_cv.cv_word_to_stack_wReg2 cv_v cv_kf
                cv_if
                  (cv_ispair cv6)
                  (backend_word_cv.cv_word_to_stack_wStackLoad
                    (cv_APPEND (cv_fst cv5) (cv_fst cv6))
                    (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 5) (cv.Pair (cv_snd cv6) (cv.Pair (cv_snd cv5) (cv_snd (cv_snd cv4)))))))
                  (cv.Num 0))
               (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (let cv6 := backend_word_cv.cv_word_to_stack_wReg2 cv_v cv_kf
                cv_if
                  (cv_ispair cv6)
                  (backend_word_cv.cv_word_to_stack_wStackLoad
                    (cv_APPEND (cv_fst cv5) (cv_fst cv6))
                    (cv.Pair (cv.Num 20) (cv.Pair (cv.Num 4) (cv.Pair (cv_snd cv6) (cv.Pair (cv_snd cv5) (cv_snd (cv_snd cv4)))))))
                  (cv.Num 0))
               (cv.Num 0))
            (cv.Num 0))))
      (cv_if
        (cv_lt (cv.Num 1) (cv_fst cv4))
        (cv_if
          (cv_lt (cv.Num 2) (cv_fst cv4))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (backend_word_cv.cv_word_to_stack_wStackLoad
                 (cv_fst cv5)
                 (cv_wRegWrite1_lam_ShMemOp_Load32_ cv_kf cv_v (cv_snd (cv_snd cv4)) (cv_snd cv5)))
               (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (backend_word_cv.cv_word_to_stack_wStackLoad
                 (cv_fst cv5)
                 (cv_wRegWrite1_lam_ShMemOp_Load16_ cv_kf cv_v (cv_snd (cv_snd cv4)) (cv_snd cv5)))
               (cv.Num 0))
            (cv.Num 0)))
        (cv_if
          (cv_lt (cv.Num 0) (cv_fst cv4))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (backend_word_cv.cv_word_to_stack_wStackLoad
                 (cv_fst cv5)
                 (cv_wRegWrite1_lam_ShMemOp_Load8_A cv_kf cv_v (cv_snd (cv_snd cv4)) (cv_snd cv5)))
               (cv.Num 0))
            (cv.Num 0))
          (cv_if
            (cv_ispair (cv_snd cv4))
            (let cv5 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv4)) cv_kf
             cv_if
               (cv_ispair cv5)
               (backend_word_cv.cv_word_to_stack_wStackLoad
                 (cv_fst cv5)
                 (cv_wRegWrite1_lam_ShMemOp_Load_Ad cv_kf cv_v (cv_snd (cv_snd cv4)) (cv_snd cv5)))
               (cv.Num 0))
            (cv.Num 0)))))
    (cv.Num 0)

/- HOL4: cv_exp_to_addr cv_v =
cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v)) (cv$Num 0)
        (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v))) (cv$Num 0)
           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v))) (cv$Num 0)
              (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
                 (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                    (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                             (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                   (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                                         (cv$Pair (cv$Num 1)
                                            (cv$Pair (cv_snd (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
                                      (cv$Num 0)))) (cv$Num 0))) (cv$Num 0))) (cv$Num 0))))) (cv$Num 0))
  (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Num 0) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv_v) (cv$Num 0))))
     (cv$Num 0)) -/
def cv_exp_to_addr (cv_v : cv) : cv :=
  cv_if
    (cv_lt (cv.Num 2) (cv_fst cv_v))
    (cv_if
      (cv_lt (cv.Num 3) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 4) (cv_fst cv_v))
        (cv.Num 0)
        (cv_if
          (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
          (cv.Num 0)
          (cv_if
            (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v)))
            (cv.Num 0)
            (cv_if
              (cv_ispair (cv_snd (cv_snd cv_v)))
              (cv_if
                (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                (cv.Num 0)
                (cv_if
                  (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                  (cv_if
                    (cv_lt (cv.Num 1) (cv_fst (cv_fst (cv_snd (cv_snd cv_v)))))
                    (cv.Num 0)
                    (cv_if
                      (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv_if
                        (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv.Num 0)
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Num 0)
                          (cv_if
                            (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            (cv_if
                              (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                              (cv.Num 0)
                              (cv.Pair
                                (cv.Num 1)
                                (cv.Pair
                                  (cv_snd (cv_fst (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
                            (cv.Num 0))))
                      (cv.Num 0)))
                  (cv.Num 0)))
              (cv.Num 0)))))
      (cv.Num 0))
    (cv_if
      (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v)) (cv.Num 0) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv_v) (cv.Num 0))))
      (cv.Num 0))

/- HOL4: cv_wRegWrite1_lam_LocValue_0 cv_x_v cv_x_r cv_y_v1 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 18) (cv$Pair cv0 (cv$Pair cv_y_v1 (cv$Num 0))))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 18) (cv$Pair (cv_fst cv_x_v) (cv$Pair cv_y_v1 (cv$Num 0))))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_LocValue_0 (cv_x_v cv_x_r cv_y_v1 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv3 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv3)
         (cv.Pair (cv.Num 18) (cv.Pair cv3 (cv.Pair cv_y_v1 (cv.Num 0))))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 18) (cv.Pair (cv_fst cv_x_v) (cv.Pair cv_y_v1 (cv.Num 0))))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv3 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_OpCurrHeap cv_x_v cv_x_r cv_y_v1 cv_y_v0 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 4) (cv$Pair cv_y_v0 (cv$Pair cv0 cv_y_v1)))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 4) (cv$Pair cv_y_v0 (cv$Pair (cv_fst cv_x_v) cv_y_v1)))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_OpCurrHeap (cv_x_v cv_x_r cv_y_v1 cv_y_v0 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv4 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv4)
         (cv.Pair (cv.Num 4) (cv.Pair cv_y_v0 (cv.Pair cv4 cv_y_v1)))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 4) (cv.Pair cv_y_v0 (cv.Pair (cv_fst cv_x_v) cv_y_v1)))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv4 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_skip_free cv_v cv_vs =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_snd cv_v)) (cv_sub (cv_fst (cv_snd cv_v)) (cv_word_to_stack_num_stack_ret (cv_fst cv_v) cv_vs)) (cv$Num 0)) (cv$Num 0) -/
def cv_skip_free (cv_v cv_vs : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (cv_if
      (cv_ispair (cv_snd cv_v))
      (cv_sub (cv_fst (cv_snd cv_v)) (backend_word_cv.cv_word_to_stack_num_stack_ret (cv_fst cv_v) cv_vs))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_wRegWrite1_lam_Get cv_x_v cv_x_r cv_y_v1 =
cv_if (cv_ispair cv_x_v)
  (cv_if (cv_ispair (cv_snd cv_x_v))
     (let
        cv0 = cv_div cv_x_r (cv$Num 2)
      in
        cv_if (cv_sub (cv_fst cv_x_v) cv0) (cv$Pair (cv$Num 2) (cv$Pair cv0 cv_y_v1))
          (cv$Pair (cv$Num 6)
             (cv$Pair (cv$Pair (cv$Num 2) (cv$Pair (cv_fst cv_x_v) cv_y_v1))
                (cv$Pair (cv$Num 25) (cv$Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv$Num 1)) (cv_sub cv0 (cv_fst cv_x_v))))))))
     (cv$Num 0)) (cv$Num 0) -/
def cv_wRegWrite1_lam_Get (cv_x_v cv_x_r cv_y_v1 : cv) : cv :=
  cv_if
    (cv_ispair cv_x_v)
    (cv_if
      (cv_ispair (cv_snd cv_x_v))
      (let cv3 := cv_div cv_x_r (cv.Num 2)
       cv_if
         (cv_sub (cv_fst cv_x_v) cv3)
         (cv.Pair (cv.Num 2) (cv.Pair cv3 cv_y_v1))
         (cv.Pair
           (cv.Num 6)
           (cv.Pair
             (cv.Pair (cv.Num 2) (cv.Pair (cv_fst cv_x_v) cv_y_v1))
             (cv.Pair
               (cv.Num 25)
               (cv.Pair (cv_fst cv_x_v) (cv_sub (cv_sub (cv_fst (cv_snd cv_x_v)) (cv.Num 1)) (cv_sub cv3 (cv_fst cv_x_v))))))))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_comp_x64 cv_perf cv_v cv_bs cv_kf =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 19) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 22) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 23) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 24) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (let
                         cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                       in
                         cv_if (cv_ispair cv1)
                           (cv$Pair
                              (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                 (cv_wRegWrite1_lam_If_Equal_Reg_In cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) (cv_snd cv0))) cv_bs) (cv$Num 0)) (cv$Num 0))
                 (let
                    cv0 = cv_exp_to_addr (cv_snd (cv_snd (cv_snd cv_v)))
                  in
                    cv_if (cv_ispair cv0) (cv$Pair (cv_wShareInst (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv0) cv_kf) cv_bs)
                      (cv$Pair (cv$Num 0) cv_bs)))
              (cv$Pair
                 (cv$Pair (cv$Num 16)
                    (cv$Pair (cv_fst (cv_snd cv_v))
                       (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))
                          (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))
                             (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 2))
                                (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 2)) (cv$Num 0))))))) cv_bs))
           (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv_v)) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (let
                         cv1 = cv_word_to_stack_wReg2 (cv_snd (cv_snd cv_v)) cv_kf
                       in
                         cv_if (cv_ispair cv1)
                           (cv$Pair
                              (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                 (cv$Pair (cv$Num 21) (cv$Pair (cv_snd cv0) (cv_snd cv1)))) cv_bs) (cv$Num 0)) (cv$Num 0))
                 (let
                    cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (let
                         cv1 = cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf
                       in
                         cv_if (cv_ispair cv1)
                           (cv$Pair
                              (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv1))
                                 (cv$Pair (cv$Num 19)
                                    (cv$Pair (cv_div (cv_fst (cv_snd cv_v)) (cv$Num 2))
                                       (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd cv_v))) (cv$Num 2))
                                          (cv$Pair (cv_div (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv$Num 2))
                                             (cv$Pair (cv_snd cv0) (cv$Pair (cv_snd cv1) (cv$Num 0)))))))) cv_bs) (cv$Num 0)) (cv$Num 0)))
              (cv$Pair (cv_wRegWrite1_lam_LocValue_0 cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_bs)))
        (cv_if (cv_lt (cv$Num 15) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 16) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 17) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd cv_v))) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (cv$Pair
                         (cv_word_to_stack_wStackLoad (cv_fst cv0)
                            (cv_wRegWrite1_lam_OpCurrHeap cv_kf (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv0) (cv_fst (cv_snd cv_v)))) cv_bs)
                      (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 15) (cv_snd cv_v)) cv_bs)) (cv$Pair (cv$Pair (cv$Num 14) (cv_snd cv_v)) cv_bs))
           (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd cv_v)) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (cv$Pair
                         (cv_word_to_stack_wStackLoad (cv_fst cv0)
                            (cv_word_to_stack_SeqStackFree (cv_skip_free cv_kf (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 13) (cv_snd cv0)))) cv_bs)
                      (cv$Num 0)) (cv$Pair (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair (cv$Num 0) (cv$Num 5)) (cv$Num 0)))) cv_bs))
              (let
                 cv0 =
                   cv_word_to_stack_insert_bitmap
                     (cv_word_to_stack_const_words_to_bitmap (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5)))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) cv_bs
               in
                 cv_if (cv_ispair cv0)
                   (cv$Pair
                      (cv$Pair (cv$Num 6)
                         (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv_snd cv0))))
                            (cv$Pair (cv$Num 11) (cv$Pair (cv_fst cv_kf) (cv$Pair (cv_add (cv_fst cv_kf) (cv$Num 1)) (cv$Pair (cv$Num 1) (cv$Num 6)))))))
                      (cv_fst cv0)) (cv$Num 0)))))
     (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_to_stack_wLive (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv_snd (cv_snd cv_v)) cv_bs cv_kf
                  in
                    cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst cv0) (cv$Pair (cv$Num 10) (cv$Num 1)))) (cv_snd cv0))
                      (cv$Num 0))
                 (let
                    cv0 = cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd cv_v))) cv_bs cv_kf
                  in
                    cv_if (cv_ispair cv0) (cv$Pair (cv$Pair (cv$Num 8) (cv_fst cv0)) (cv_snd cv0)) (cv$Num 0)))
              (let
                 cv0 = cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
               in
                 cv_if (cv_ispair cv0)
                   (let
                      cv1 = cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_bs cv_kf
                    in
                      cv_if (cv_ispair cv1)
                        (let
                           cv2 = cv_comp_x64 cv_perf (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv1) cv_kf
                         in
                           cv_if (cv_ispair cv2)
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_if
                                   (cv_if
                                      (cv_if (cv_int_lt (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_int_neg (cv$Num 2147483648))) (cv$Num 0)
                                         (cv$Num 1))
                                      (cv_if (cv_int_lt (cv$Num 2147483647) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) (cv$Num 1))
                                      (cv$Num 0))
                                   (cv$Pair
                                      (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                         (cv$Pair (cv$Num 7)
                                            (cv$Pair (cv_fst (cv_snd cv_v))
                                               (cv$Pair (cv_snd cv0)
                                                  (cv$Pair (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                                     (cv$Pair (cv_fst cv1) (cv_fst cv2))))))) (cv_snd cv2))
                                   (let
                                      cv3 = cv_add (cv_fst cv_kf) (cv$Num 1)
                                    in
                                      cv$Pair
                                        (cv$Pair (cv$Num 6)
                                           (cv$Pair
                                              (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 1) (cv$Pair cv3 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
                                              (cv_word_to_stack_wStackLoad (cv_fst cv0)
                                                 (cv$Pair (cv$Num 7)
                                                    (cv$Pair (cv_fst (cv_snd cv_v))
                                                       (cv$Pair (cv_snd cv0) (cv$Pair (cv$Pair (cv$Num 0) cv3) (cv$Pair (cv_fst cv1) (cv_fst cv2)))))))))
                                        (cv_snd cv2)))
                                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (let
                                      cv3 = cv_word_to_stack_wReg2 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                                    in
                                      cv_if (cv_ispair cv3)
                                        (cv$Pair
                                           (cv_word_to_stack_wStackLoad (cv_APPEND (cv_fst cv0) (cv_fst cv3))
                                              (cv$Pair (cv$Num 7)
                                                 (cv$Pair (cv_fst (cv_snd cv_v))
                                                    (cv$Pair (cv_snd cv0)
                                                       (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv3)) (cv$Pair (cv_fst cv1) (cv_fst cv2)))))))
                                           (cv_snd cv2)) (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)))
           (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                 (let
                    cv0 = cv_comp_x64 cv_perf (cv_fst (cv_snd cv_v)) cv_bs cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (let
                         cv1 = cv_comp_x64 cv_perf (cv_snd (cv_snd cv_v)) (cv_snd cv0) cv_kf
                       in
                         cv_if (cv_ispair cv1) (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv_fst cv0) (cv_fst cv1))) (cv_snd cv1)) (cv$Num 0)) (cv$Num 0))
                 (let
                    cv0 = cv_word_to_stack_call_dest (cv_fst (cv_snd (cv_snd cv_v))) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                  in
                    cv_if (cv_ispair cv0)
                      (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                         (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                            (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                     (let
                                        cv1 =
                                          cv_word_to_stack_wLive (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5)))
                                            (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) cv_bs cv_kf
                                      in
                                        cv_if (cv_ispair cv1)
                                          (let
                                             cv2 = cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd cv1) cv_kf
                                           in
                                             cv_if (cv_ispair cv2)
                                               (let
                                                  cv3 =
                                                    cv_if cv_perf
                                                      (cv_word_to_stack_perf_call_prefix
                                                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                         (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) (cv_fst cv_kf))
                                                      (cv$Num 0);
                                                  cv4 = cv_if cv_perf (cv_word_to_stack_perf_call_suffix (cv$Num 0)) (cv$Num 0)
                                                in
                                                  cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                             (let
                                                                cv5 =
                                                                  cv$Pair (cv$Num 6)
                                                                    (cv$Pair cv4
                                                                       (cv_word_to_stack_copy_ret cv_perf (cv$Num 1) cv_kf
                                                                          (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                                                          (cv_word_to_stack_PopHandler cv_perf cv_kf (cv_fst cv2))));
                                                                cv6 =
                                                                  cv_comp_x64 cv_perf
                                                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv_snd cv2)
                                                                    cv_kf
                                                              in
                                                                cv_if (cv_ispair cv6)
                                                                  (cv$Pair
                                                                     (cv$Pair (cv$Num 6)
                                                                        (cv$Pair (cv_fst cv0)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair (cv_fst cv1)
                                                                                 (cv$Pair (cv$Num 6)
                                                                                    (cv$Pair
                                                                                       (cv_word_to_stack_PushHandler cv_perf
                                                                                          (cv_fst
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                                          (cv_snd
                                                                                             (cv_snd
                                                                                                (cv_snd
                                                                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                                          cv_kf)
                                                                                       (cv$Pair (cv$Num 6)
                                                                                          (cv$Pair
                                                                                             (cv_word_to_stack_StackHandlerArgs cv_perf (cv_snd cv0)
                                                                                                (cv_add
                                                                                                   (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                                                                   (cv$Num 1)) cv_kf)
                                                                                             (cv$Pair (cv$Num 6)
                                                                                                (cv$Pair cv3
                                                                                                   (cv$Pair (cv$Num 5)
                                                                                                      (cv$Pair
                                                                                                         (cv$Pair (cv$Num 1)
                                                                                                            (cv$Pair cv5
                                                                                                               (cv$Pair (cv$Num 0)
                                                                                                                  (cv$Pair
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
                                                                                                                                       (cv_snd cv_v)))))))))))
                                                                                                         (cv$Pair (cv_snd cv0)
                                                                                                            (cv$Pair (cv$Num 1)
                                                                                                               (cv$Pair (cv_fst cv6)
                                                                                                                  (cv$Pair
                                                                                                                     (cv_fst
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd cv_v))))))))
                                                                                                                     (cv_snd
                                                                                                                        (cv_snd
                                                                                                                           (cv_snd
                                                                                                                              (cv_snd
                                                                                                                                 (cv_snd
                                                                                                                                    (cv_snd
                                                                                                                                       (cv_snd
                                                                                                                                          (cv_snd cv_v))))))))))))))))))))))))
                                                                     (cv_snd cv6)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                                                    (let
                                                       cv5 =
                                                         cv$Pair (cv$Num 6)
                                                           (cv$Pair cv4
                                                              (cv_word_to_stack_copy_ret cv_perf (cv$Num 0) cv_kf
                                                                 (cv_fst (cv_snd (cv_fst (cv_snd cv_v)))) (cv_fst cv2)))
                                                     in
                                                       cv$Pair
                                                         (cv$Pair (cv$Num 6)
                                                            (cv$Pair (cv_fst cv0)
                                                               (cv$Pair (cv$Num 6)
                                                                  (cv$Pair (cv_fst cv1)
                                                                     (cv$Pair (cv$Num 6)
                                                                        (cv$Pair
                                                                           (cv_word_to_stack_StackArgs (cv_snd cv0)
                                                                              (cv_add (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 1))
                                                                              cv_kf)
                                                                           (cv$Pair (cv$Num 6)
                                                                              (cv$Pair cv3
                                                                                 (cv$Pair (cv$Num 5)
                                                                                    (cv$Pair
                                                                                       (cv$Pair (cv$Num 1)
                                                                                          (cv$Pair cv5
                                                                                             (cv$Pair (cv$Num 0)
                                                                                                (cv$Pair
                                                                                                   (cv_fst
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                                                                   (cv_snd
                                                                                                      (cv_snd
                                                                                                         (cv_snd
                                                                                                            (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                                                                                       (cv$Pair (cv_snd cv0) (cv$Num 0)))))))))))) (cv_snd cv2)))
                                               (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0))
                         (cv$Pair
                            (cv$Pair (cv$Num 6)
                               (cv$Pair (cv_fst cv0)
                                  (cv_word_to_stack_SeqStackFree
                                     (cv_word_to_stack_stack_free (cv_snd cv0) (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf)
                                     (cv$Pair (cv$Num 5) (cv$Pair (cv$Num 0) (cv$Pair (cv_snd cv0) (cv$Num 0))))))) cv_bs)) (cv$Num 0)))
              (cv_comp_x64 cv_perf (cv_snd cv_v) cv_bs cv_kf)))
        (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v)) (cv$Pair (cv$Num 0) cv_bs)
                 (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 5)) (cv$Pair (cv$Num 0) cv_bs)
                    (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 0) cv_bs)
                       (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) (cv$Pair (cv$Num 0) cv_bs)
                             (let
                                cv0 = cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd cv_v))) cv_kf
                              in
                                cv_if (cv_ispair cv0)
                                  (cv$Pair
                                     (cv_word_to_stack_wStackLoad (cv_fst cv0) (cv$Pair (cv$Num 3) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd cv0))))
                                     cv_bs) (cv$Num 0))) (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 0) cv_bs) (cv$Num 0))))))
              (cv$Pair (cv_wRegWrite1_lam_Get cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_bs))
           (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 0) cv_bs)
                 (cv$Pair (cv_word_to_stack_wInst (cv_arch_wordsize (cv$Num 5)) (cv_snd cv_v) cv_kf) cv_bs))
              (cv$Pair (cv_word_to_stack_wMove (cv_snd (cv_snd cv_v)) cv_kf) cv_bs)))))
  (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Pair (cv$Num 17) cv_bs) (cv$Pair (cv$Num 0) cv_bs)) -/
def cv_comp_x64 (cv_perf cv_v cv_bs cv_kf : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
      cv_if
        (cv_lt (cv.Num 19) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 22) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 23) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 24) (cv_fst cv_v))
              (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
               cv_if
                 (cv_ispair cv4)
                 (let cv5 := backend_word_cv.cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv_kf
                  cv_if
                    (cv_ispair cv5)
                    (cv.Pair
                      (backend_word_cv.cv_word_to_stack_wStackLoad
                        (cv_APPEND (cv_fst cv4) (cv_fst cv5))
                        (cv_wRegWrite1_lam_If_Equal_Reg_In
                          cv_kf
                          (cv_fst (cv_snd cv_v))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_snd cv5)
                          (cv_snd cv4)))
                      cv_bs)
                    (cv.Num 0))
                 (cv.Num 0))
              (let cv4 := cv_exp_to_addr (cv_snd (cv_snd (cv_snd cv_v)))
               cv_if
                 (cv_ispair cv4)
                 (cv.Pair (cv_wShareInst (cv_fst (cv_snd cv_v)) (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv4) cv_kf) cv_bs)
                 (cv.Pair (cv.Num 0) cv_bs)))
            (cv.Pair
              (cv.Pair
                (cv.Num 16)
                (cv.Pair
                  (cv_fst (cv_snd cv_v))
                  (cv.Pair
                    (cv_div (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2))
                    (cv.Pair
                      (cv_div (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))
                      (cv.Pair
                        (cv_div (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 2))
                        (cv.Pair (cv_div (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv.Num 2)) (cv.Num 0)))))))
              cv_bs))
          (cv_if
            (cv_lt (cv.Num 20) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 21) (cv_fst cv_v))
              (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv_v)) cv_kf
               cv_if
                 (cv_ispair cv4)
                 (let cv5 := backend_word_cv.cv_word_to_stack_wReg2 (cv_snd (cv_snd cv_v)) cv_kf
                  cv_if
                    (cv_ispair cv5)
                    (cv.Pair
                      (backend_word_cv.cv_word_to_stack_wStackLoad
                        (cv_APPEND (cv_fst cv4) (cv_fst cv5))
                        (cv.Pair (cv.Num 21) (cv.Pair (cv_snd cv4) (cv_snd cv5))))
                      cv_bs)
                    (cv.Num 0))
                 (cv.Num 0))
              (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
               cv_if
                 (cv_ispair cv4)
                 (let cv5 := backend_word_cv.cv_word_to_stack_wReg2 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) cv_kf
                  cv_if
                    (cv_ispair cv5)
                    (cv.Pair
                      (backend_word_cv.cv_word_to_stack_wStackLoad
                        (cv_APPEND (cv_fst cv4) (cv_fst cv5))
                        (cv.Pair
                          (cv.Num 19)
                          (cv.Pair
                            (cv_div (cv_fst (cv_snd cv_v)) (cv.Num 2))
                            (cv.Pair
                              (cv_div (cv_fst (cv_snd (cv_snd cv_v))) (cv.Num 2))
                              (cv.Pair
                                (cv_div (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv.Num 2))
                                (cv.Pair (cv_snd cv4) (cv.Pair (cv_snd cv5) (cv.Num 0))))))))
                      cv_bs)
                    (cv.Num 0))
                 (cv.Num 0)))
            (cv.Pair (cv_wRegWrite1_lam_LocValue_0 cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_bs)))
        (cv_if
          (cv_lt (cv.Num 15) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 16) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 17) (cv_fst cv_v))
              (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd cv_v))) cv_kf
               cv_if
                 (cv_ispair cv4)
                 (cv.Pair
                   (backend_word_cv.cv_word_to_stack_wStackLoad
                     (cv_fst cv4)
                     (cv_wRegWrite1_lam_OpCurrHeap cv_kf (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd cv4) (cv_fst (cv_snd cv_v))))
                   cv_bs)
                 (cv.Num 0))
              (cv.Pair (cv.Pair (cv.Num 15) (cv_snd cv_v)) cv_bs))
            (cv.Pair (cv.Pair (cv.Num 14) (cv_snd cv_v)) cv_bs))
          (cv_if
            (cv_lt (cv.Num 13) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 14) (cv_fst cv_v))
              (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd cv_v)) cv_kf
               cv_if
                 (cv_ispair cv4)
                 (cv.Pair
                   (backend_word_cv.cv_word_to_stack_wStackLoad
                     (cv_fst cv4)
                     (backend_word_cv.cv_word_to_stack_SeqStackFree
                       (cv_skip_free cv_kf (cv_snd (cv_snd cv_v)))
                       (cv.Pair (cv.Num 13) (cv_snd cv4))))
                   cv_bs)
                 (cv.Num 0))
              (cv.Pair (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair (cv.Num 0) (cv.Num 5)) (cv.Num 0)))) cv_bs))
            (let cv4 := backend_cv.cv_word_to_stack_insert_bitmap
                (backend_word_cv.cv_word_to_stack_const_words_to_bitmap
                  (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  (cv_LENGTH (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                cv_bs
             cv_if
               (cv_ispair cv4)
               (cv.Pair
                 (cv.Pair
                   (cv.Num 6)
                   (cv.Pair
                     (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 1) (cv_snd cv4))))
                     (cv.Pair
                       (cv.Num 11)
                       (cv.Pair (cv_fst cv_kf) (cv.Pair (cv_add (cv_fst cv_kf) (cv.Num 1)) (cv.Pair (cv.Num 1) (cv.Num 6)))))))
                 (cv_fst cv4))
               (cv.Num 0))))
    else
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
              let cv4 := backend_word_cv.cv_word_to_stack_wLive
                  (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
                  (cv_snd (cv_snd cv_v))
                  cv_bs
                  cv_kf
              cv_if
                (cv_ispair cv4)
                (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst cv4) (cv.Pair (cv.Num 10) (cv.Num 1)))) (cv_snd cv4))
                (cv.Num 0)
            else
              let cv4 := cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd cv_v))) cv_bs cv_kf
              cv_if (cv_ispair cv4) (cv.Pair (cv.Pair (cv.Num 8) (cv_fst cv4)) (cv_snd cv4)) (cv.Num 0)
          else
            let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_fst (cv_snd (cv_snd cv_v))) cv_kf
            if h : c2b (cv_ispair cv4) then
              let cv5 := cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_bs cv_kf
              if h : c2b (cv_ispair cv5) then
                let cv6 := cv_comp_x64 cv_perf (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd cv5) cv_kf
                cv_if
                  (cv_ispair cv6)
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                    (cv_if
                      (cv_if
                        (cv_if
                          (cv_int_lt (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_int_neg (cv.Num 2147483648)))
                          (cv.Num 0)
                          (cv.Num 1))
                        (cv_if
                          (cv_int_lt (cv.Num 2147483647) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv.Num 0)
                          (cv.Num 1))
                        (cv.Num 0))
                      (cv.Pair
                        (backend_word_cv.cv_word_to_stack_wStackLoad
                          (cv_fst cv4)
                          (cv.Pair
                            (cv.Num 7)
                            (cv.Pair
                              (cv_fst (cv_snd cv_v))
                              (cv.Pair
                                (cv_snd cv4)
                                (cv.Pair
                                  (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Pair (cv_fst cv5) (cv_fst cv6)))))))
                        (cv_snd cv6))
                      (let cv7 := cv_add (cv_fst cv_kf) (cv.Num 1)
                       cv.Pair
                         (cv.Pair
                           (cv.Num 6)
                           (cv.Pair
                             (cv.Pair
                               (cv.Num 1)
                               (cv.Pair (cv.Num 1) (cv.Pair cv7 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))
                             (backend_word_cv.cv_word_to_stack_wStackLoad
                               (cv_fst cv4)
                               (cv.Pair
                                 (cv.Num 7)
                                 (cv.Pair
                                   (cv_fst (cv_snd cv_v))
                                   (cv.Pair (cv_snd cv4) (cv.Pair (cv.Pair (cv.Num 0) cv7) (cv.Pair (cv_fst cv5) (cv_fst cv6)))))))))
                         (cv_snd cv6)))
                    (cv_if
                      (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                      (let cv7 := backend_word_cv.cv_word_to_stack_wReg2 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) cv_kf
                       cv_if
                         (cv_ispair cv7)
                         (cv.Pair
                           (backend_word_cv.cv_word_to_stack_wStackLoad
                             (cv_APPEND (cv_fst cv4) (cv_fst cv7))
                             (cv.Pair
                               (cv.Num 7)
                               (cv.Pair
                                 (cv_fst (cv_snd cv_v))
                                 (cv.Pair
                                   (cv_snd cv4)
                                   (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv7)) (cv.Pair (cv_fst cv5) (cv_fst cv6)))))))
                           (cv_snd cv6))
                         (cv.Num 0))
                      (cv.Num 0)))
                  (cv.Num 0)
              else
                cv.Num 0
            else
              cv.Num 0
        else
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
              let cv4 := cv_comp_x64 cv_perf (cv_fst (cv_snd cv_v)) cv_bs cv_kf
              if h : c2b (cv_ispair cv4) then
                let cv5 := cv_comp_x64 cv_perf (cv_snd (cv_snd cv_v)) (cv_snd cv4) cv_kf
                cv_if (cv_ispair cv5) (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv_fst cv4) (cv_fst cv5))) (cv_snd cv5)) (cv.Num 0)
              else
                cv.Num 0
            else
              let cv4 := backend_word_cv.cv_word_to_stack_call_dest
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  cv_kf
              if h : c2b (cv_ispair cv4) then
                if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          let cv5 := backend_word_cv.cv_word_to_stack_wLive
                              (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
                              (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                              cv_bs
                              cv_kf
                          if h : c2b (cv_ispair cv5) then
                            let cv6 := cv_comp_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) (cv_snd cv5) cv_kf
                            if h : c2b (cv_ispair cv6) then
                              let cv7 := cv_if
                                  cv_perf
                                  (backend_word_cv.cv_word_to_stack_perf_call_prefix
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_fst cv_kf))
                                  (cv.Num 0)
                              let cv8 := cv_if cv_perf (backend_word_cv.cv_word_to_stack_perf_call_suffix (cv.Num 0)) (cv.Num 0)
                              if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                                      let cv9 := cv.Pair
                                          (cv.Num 6)
                                          (cv.Pair
                                            cv8
                                            (backend_word_cv.cv_word_to_stack_copy_ret
                                              cv_perf
                                              (cv.Num 1)
                                              cv_kf
                                              (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                              (backend_word_cv.cv_word_to_stack_PopHandler cv_perf cv_kf (cv_fst cv6))))
                                      let cv10 := cv_comp_x64
                                          cv_perf
                                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                          (cv_snd cv6)
                                          cv_kf
                                      cv_if
                                        (cv_ispair cv10)
                                        (cv.Pair
                                          (cv.Pair
                                            (cv.Num 6)
                                            (cv.Pair
                                              (cv_fst cv4)
                                              (cv.Pair
                                                (cv.Num 6)
                                                (cv.Pair
                                                  (cv_fst cv5)
                                                  (cv.Pair
                                                    (cv.Num 6)
                                                    (cv.Pair
                                                      (backend_word_cv.cv_word_to_stack_PushHandler
                                                        cv_perf
                                                        (cv_fst
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                        (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                        cv_kf)
                                                      (cv.Pair
                                                        (cv.Num 6)
                                                        (cv.Pair
                                                          (backend_word_cv.cv_word_to_stack_StackHandlerArgs
                                                            cv_perf
                                                            (cv_snd cv4)
                                                            (cv_add
                                                              (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                                              (cv.Num 1))
                                                            cv_kf)
                                                          (cv.Pair
                                                            (cv.Num 6)
                                                            (cv.Pair
                                                              cv7
                                                              (cv.Pair
                                                                (cv.Num 5)
                                                                (cv.Pair
                                                                  (cv.Pair
                                                                    (cv.Num 1)
                                                                    (cv.Pair
                                                                      cv9
                                                                      (cv.Pair
                                                                        (cv.Num 0)
                                                                        (cv.Pair
                                                                          (cv_fst
                                                                            (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                                                                  (cv.Pair
                                                                    (cv_snd cv4)
                                                                    (cv.Pair
                                                                      (cv.Num 1)
                                                                      (cv.Pair
                                                                        (cv_fst cv10)
                                                                        (cv.Pair
                                                                          (cv_fst
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                                                          (cv_snd
                                                                            (cv_snd
                                                                              (cv_snd
                                                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))))))))))))))
                                          (cv_snd cv10))
                                        (cv.Num 0)
                                    else
                                      cv.Num 0
                                  else
                                    cv.Num 0
                                else
                                  cv.Num 0
                              else
                                let cv9 := cv.Pair
                                    (cv.Num 6)
                                    (cv.Pair
                                      cv8
                                      (backend_word_cv.cv_word_to_stack_copy_ret
                                        cv_perf
                                        (cv.Num 0)
                                        cv_kf
                                        (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                                        (cv_fst cv6)))
                                cv.Pair
                                  (cv.Pair
                                    (cv.Num 6)
                                    (cv.Pair
                                      (cv_fst cv4)
                                      (cv.Pair
                                        (cv.Num 6)
                                        (cv.Pair
                                          (cv_fst cv5)
                                          (cv.Pair
                                            (cv.Num 6)
                                            (cv.Pair
                                              (backend_word_cv.cv_word_to_stack_StackArgs
                                                (cv_snd cv4)
                                                (cv_add (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv.Num 1))
                                                cv_kf)
                                              (cv.Pair
                                                (cv.Num 6)
                                                (cv.Pair
                                                  cv7
                                                  (cv.Pair
                                                    (cv.Num 5)
                                                    (cv.Pair
                                                      (cv.Pair
                                                        (cv.Num 1)
                                                        (cv.Pair
                                                          cv9
                                                          (cv.Pair
                                                            (cv.Num 0)
                                                            (cv.Pair
                                                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                              (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                                                      (cv.Pair (cv_snd cv4) (cv.Num 0))))))))))))
                                  (cv_snd cv6)
                            else
                              cv.Num 0
                          else
                            cv.Num 0
                        else
                          cv.Num 0
                      else
                        cv.Num 0
                    else
                      cv.Num 0
                  else
                    cv.Num 0
                else
                  cv.Pair
                    (cv.Pair
                      (cv.Num 6)
                      (cv.Pair
                        (cv_fst cv4)
                        (backend_word_cv.cv_word_to_stack_SeqStackFree
                          (backend_word_cv.cv_word_to_stack_stack_free
                            (cv_snd cv4)
                            (cv_LENGTH (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                            cv_kf)
                          (cv.Pair (cv.Num 5) (cv.Pair (cv.Num 0) (cv.Pair (cv_snd cv4) (cv.Num 0)))))))
                    cv_bs
              else
                cv.Num 0
          else
            cv_comp_x64 cv_perf (cv_snd cv_v) cv_bs cv_kf
      else
        cv_if
          (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 4) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 5) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) cv_bs)
              (cv_if
                (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 5))
                (cv.Pair (cv.Num 0) cv_bs)
                (cv_if
                  (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd cv_v))))
                  (cv.Pair (cv.Num 0) cv_bs)
                  (cv_if
                    (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (cv_if
                      (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv.Pair (cv.Num 0) cv_bs)
                      (let cv4 := backend_word_cv.cv_word_to_stack_wReg1 (cv_snd (cv_snd (cv_snd cv_v))) cv_kf
                       cv_if
                         (cv_ispair cv4)
                         (cv.Pair
                           (backend_word_cv.cv_word_to_stack_wStackLoad
                             (cv_fst cv4)
                             (cv.Pair (cv.Num 3) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd cv4))))
                           cv_bs)
                         (cv.Num 0)))
                    (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 0) cv_bs) (cv.Num 0))))))
            (cv.Pair (cv_wRegWrite1_lam_Get cv_kf (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))) cv_bs))
          (cv_if
            (cv_lt (cv.Num 1) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 2) (cv_fst cv_v))
              (cv.Pair (cv.Num 0) cv_bs)
              (cv.Pair (backend_word_cv.cv_word_to_stack_wInst (cv_arch_wordsize (cv.Num 5)) (cv_snd cv_v) cv_kf) cv_bs))
            (cv.Pair (backend_word_cv.cv_word_to_stack_wMove (cv_snd (cv_snd cv_v)) cv_kf) cv_bs))
  else
    cv_if (cv_lt (cv.Num 0) cv_v) (cv.Pair (cv.Num 17) cv_bs) (cv.Pair (cv.Num 0) cv_bs)
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_compile_prog_x64 cv_perf cv_prog cv_arg_count cv_reg_count cv_bitmaps =
(let
   cv0 = cv_sub cv_arg_count cv_reg_count;
   cv1 =
     cv_max
       (cv_sub (cv_add (cv_div (cv_wordLang_max_var (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv_prog) (cv$Num 2)) (cv$Num 1))
          cv_reg_count) cv0;
   cv2 = cv_if (cv_sub cv1 (cv$Num 0)) (cv_add cv1 (cv$Num 1)) (cv$Num 0);
   cv3 = cv_comp_x64 cv_perf cv_prog cv_bitmaps (cv$Pair cv_reg_count (cv$Pair cv2 cv1))
 in
   cv_if (cv_ispair cv3) (cv$Pair (cv$Pair (cv$Num 6) (cv$Pair (cv$Pair (cv$Num 23) (cv_sub cv2 cv0)) (cv_fst cv3))) (cv$Pair cv2 (cv_snd cv3)))
     (cv$Num 0)) -/
def cv_compile_prog_x64 (cv_perf cv_prog cv_arg_count cv_reg_count cv_bitmaps : cv) : cv :=
  let cv5 := cv_sub cv_arg_count cv_reg_count
  let cv6 := cv_max
      (cv_sub
        (cv_add
          (cv_div
            (backend_word_cv.cv_wordLang_max_var (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) cv_prog)
            (cv.Num 2))
          (cv.Num 1))
        cv_reg_count)
      cv5
  let cv7 := cv_if (cv_sub cv6 (cv.Num 0)) (cv_add cv6 (cv.Num 1)) (cv.Num 0)
  let cv8 := cv_comp_x64 cv_perf cv_prog cv_bitmaps (cv.Pair cv_reg_count (cv.Pair cv7 cv6))
  cv_if
    (cv_ispair cv8)
    (cv.Pair (cv.Pair (cv.Num 6) (cv.Pair (cv.Pair (cv.Num 23) (cv_sub cv7 cv5)) (cv_fst cv8))) (cv.Pair cv7 (cv_snd cv8)))
    (cv.Num 0)

/- HOL4: cv_compile_word_to_stack_x64 cv_perf cv_k cv_v cv_bitmaps =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_fst cv_v))
     (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst cv_v))))
           (let
              cv0 = cv_compile_prog_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_fst (cv_snd (cv_fst cv_v))) cv_k cv_bitmaps
            in
              cv_if (cv_ispair cv0)
                (cv_if (cv_ispair (cv_snd cv0))
                   (let
                      cv1 = cv_compile_word_to_stack_x64 cv_perf cv_k (cv_snd cv_v) (cv_snd (cv_snd cv0))
                    in
                      cv_if (cv_ispair cv1)
                        (cv_if (cv_ispair (cv_snd cv1))
                           (cv$Pair
                              (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v)) (cv$Pair (cv_fst cv0) (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))) (cv_fst cv1))
                              (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv_snd (cv_snd cv1)))) (cv$Num 0)) (cv$Num 0))
                   (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) cv_bitmaps)) -/
def cv_compile_word_to_stack_x64 (cv_perf cv_k cv_v cv_bitmaps : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_ispair (cv_fst cv_v)) then
      if h : c2b (cv_ispair (cv_snd (cv_fst cv_v))) then
        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst cv_v)))) then
          let cv4 := cv_compile_prog_x64 cv_perf (cv_fst (cv_snd (cv_snd (cv_fst cv_v)))) (cv_fst (cv_snd (cv_fst cv_v))) cv_k cv_bitmaps
          if h : c2b (cv_ispair cv4) then
            if h : c2b (cv_ispair (cv_snd cv4)) then
              let cv5 := cv_compile_word_to_stack_x64 cv_perf cv_k (cv_snd cv_v) (cv_snd (cv_snd cv4))
              cv_if
                (cv_ispair cv5)
                (cv_if
                  (cv_ispair (cv_snd cv5))
                  (cv.Pair
                    (cv.Pair
                      (cv.Pair (cv_fst (cv_fst cv_v)) (cv.Pair (cv_fst cv4) (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))
                      (cv_fst cv5))
                    (cv.Pair (cv.Pair (cv_fst (cv_snd cv4)) (cv_fst (cv_snd cv5))) (cv_snd (cv_snd cv5))))
                  (cv.Num 0))
                (cv.Num 0)
            else
              cv.Num 0
          else
            cv.Num 0
        else
          cv.Num 0
      else
        cv.Num 0
    else
      cv.Num 0
  else
    cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) cv_bitmaps)
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_from_word_x64 cv_c cv_p =
(let
   cv0 =
     (let
        cv0 = cv$Num 9;
        cv1 =
          cv_if (cv_stack_to_lab_recordtype.config.seldef.perf_calls (cv_backend_recordtype.config.seldef.stack_conf cv_c))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 16) (cv$Num 0))) (cv$Num 1))
            (cv$Pair (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 4) (cv$Num 0))) (cv$Num 1));
        cv2 =
          cv_compile_word_to_stack_x64 (cv_stack_to_lab_recordtype.config.seldef.perf_calls (cv_backend_recordtype.config.seldef.stack_conf cv_c)) cv0
            cv_p cv1
      in
        cv_if (cv_ispair cv2)
          (cv_if (cv_ispair (cv_snd cv2))
             (let
                cv3 = cv_sptree_fromAList (cv_MAP_UNCURRY_lam_lam_pair_CASE_ (cv_ZIP (cv$Pair (cv_fst cv2) (cv_fst (cv_snd cv2)))))
              in
                cv$Pair (cv_misc_append (cv_fst (cv_snd (cv_snd cv2))))
                  (cv$Pair (cv$Pair (cv_snd (cv_snd (cv_snd cv2))) cv3)
                     (cv$Pair (cv$Pair (cv$Num 0) (cv_fst (cv_snd cv2)))
                        (cv$Pair
                           (cv$Pair (cv$Num 5)
                              (cv$Pair
                                 (cv_word_to_stack_raise_stub
                                    (cv_stack_to_lab_recordtype.config.seldef.perf_calls (cv_backend_recordtype.config.seldef.stack_conf cv_c)) cv0)
                                 (cv$Pair
                                    (cv$Pair (cv$Num 0)
                                       (cv$Pair (cv$Num 95)
                                          (cv$Pair (cv$Num 82)
                                             (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 101) (cv$Num 0))))))))
                                    (cv$Pair (cv$Num 1) (cv$Num 0)))))
                           (cv$Pair
                              (cv$Pair (cv$Num 6)
                                 (cv$Pair (cv_word_to_stack_store_consts_stub cv0)
                                    (cv$Pair
                                       (cv$Pair (cv$Num 0)
                                          (cv$Pair (cv$Num 95)
                                             (cv$Pair (cv$Num 83)
                                                (cv$Pair (cv$Num 116)
                                                   (cv$Pair (cv$Num 111)
                                                      (cv$Pair (cv$Num 114)
                                                         (cv$Pair (cv$Num 101)
                                                            (cv$Pair (cv$Num 67)
                                                               (cv$Pair (cv$Num 111)
                                                                  (cv$Pair (cv$Num 110)
                                                                     (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 115) (cv$Num 0))))))))))))))
                                       (cv$Pair (cv$Num 1) (cv$Num 0))))) (cv_fst cv2)))))) (cv$Num 0)) (cv$Num 0))
 in
   cv_if (cv_ispair cv0)
     (cv_if (cv_ispair (cv_snd cv0))
        (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
           (let
              cv1 =
                cv_if (cv_ispair cv_c)
                  (cv$Pair (cv_fst cv_c)
                     (cv$Pair (cv_fst (cv_snd cv_c))
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_c)))
                           (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                              (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                                 (cv$Pair (cv_fst (cv_snd cv0))
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
                  (cv$Num 0)
            in
              cv_from_stack_x64 cv1 (cv_snd (cv_snd (cv_snd cv0))) (cv_fst cv0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) -/
def cv_from_word_x64 (cv_c cv_p : cv) : cv :=
  let cv2 := let cv2 := cv.Num 9
    let cv3 := cv_if
        (backend_cv.cv_stack_to_lab_recordtype.config.seldef.perf_calls
          (backend_cv.cv_backend_recordtype.config.seldef.stack_conf cv_c))
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 16) (cv.Num 0))) (cv.Num 1))
        (cv.Pair (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 4) (cv.Num 0))) (cv.Num 1))
    let cv4 := cv_compile_word_to_stack_x64
        (backend_cv.cv_stack_to_lab_recordtype.config.seldef.perf_calls
          (backend_cv.cv_backend_recordtype.config.seldef.stack_conf cv_c))
        cv2
        cv_p
        cv3
    cv_if
      (cv_ispair cv4)
      (cv_if
        (cv_ispair (cv_snd cv4))
        (let cv5 := basis_cv.cv_sptree_fromAList (cv_MAP_UNCURRY_lam_lam_pair_CASE_ (cv_ZIP (cv.Pair (cv_fst cv4) (cv_fst (cv_snd cv4)))))
         cv.Pair
           (basis_cv.cv_misc_append (cv_fst (cv_snd (cv_snd cv4))))
           (cv.Pair
             (cv.Pair (cv_snd (cv_snd (cv_snd cv4))) cv5)
             (cv.Pair
               (cv.Pair (cv.Num 0) (cv_fst (cv_snd cv4)))
               (cv.Pair
                 (cv.Pair
                   (cv.Num 5)
                   (cv.Pair
                     (backend_word_cv.cv_word_to_stack_raise_stub
                       (backend_cv.cv_stack_to_lab_recordtype.config.seldef.perf_calls
                         (backend_cv.cv_backend_recordtype.config.seldef.stack_conf cv_c))
                       cv2)
                     (cv.Pair
                       (cv.Pair
                         (cv.Num 0)
                         (cv.Pair
                           (cv.Num 95)
                           (cv.Pair
                             (cv.Num 82)
                             (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 101) (cv.Num 0))))))))
                       (cv.Pair (cv.Num 1) (cv.Num 0)))))
                 (cv.Pair
                   (cv.Pair
                     (cv.Num 6)
                     (cv.Pair
                       (backend_word_cv.cv_word_to_stack_store_consts_stub cv2)
                       (cv.Pair
                         (cv.Pair
                           (cv.Num 0)
                           (cv.Pair
                             (cv.Num 95)
                             (cv.Pair
                               (cv.Num 83)
                               (cv.Pair
                                 (cv.Num 116)
                                 (cv.Pair
                                   (cv.Num 111)
                                   (cv.Pair
                                     (cv.Num 114)
                                     (cv.Pair
                                       (cv.Num 101)
                                       (cv.Pair
                                         (cv.Num 67)
                                         (cv.Pair
                                           (cv.Num 111)
                                           (cv.Pair
                                             (cv.Num 110)
                                             (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 115) (cv.Num 0))))))))))))))
                         (cv.Pair (cv.Num 1) (cv.Num 0)))))
                   (cv_fst cv4))))))
        (cv.Num 0))
      (cv.Num 0)
  cv_if
    (cv_ispair cv2)
    (cv_if
      (cv_ispair (cv_snd cv2))
      (cv_if
        (cv_ispair (cv_snd (cv_snd cv2)))
        (let cv3 := cv_if
            (cv_ispair cv_c)
            (cv.Pair
              (cv_fst cv_c)
              (cv.Pair
                (cv_fst (cv_snd cv_c))
                (cv.Pair
                  (cv_fst (cv_snd (cv_snd cv_c)))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_c))))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))
                      (cv.Pair
                        (cv_fst (cv_snd cv2))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))
                            (cv.Pair
                              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c)))))))))
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_c))))))))))))))))))))
            (cv.Num 0)
         cv_from_stack_x64 cv3 (cv_snd (cv_snd (cv_snd cv2))) (cv_fst cv2))
        (cv.Num 0))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_get_forced_x64 cv_v cv_acc =
cv_if (cv_ispair cv_v)
  (cv_if (cv_lt (cv$Num 12) (cv_fst cv_v)) cv_acc
     (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) cv_acc (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd cv_v))) cv_acc))
              (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                 (cv_get_forced_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_acc)))
           (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v)) (cv_get_forced_x64 (cv_fst (cv_snd cv_v)) (cv_get_forced_x64 (cv_snd (cv_snd cv_v)) cv_acc))
                 (cv_if (cv_ispair (cv_fst (cv_snd cv_v)))
                    (cv_if (cv_ispair (cv_snd (cv_fst (cv_snd cv_v))))
                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))
                             (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                         (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                            (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc)) (cv$Num 0))
                                      (cv$Num 0)) (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc)) (cv$Num 0))
                             (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) cv_acc)) (cv_get_forced_x64 (cv_snd cv_v) cv_acc)))
        (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) cv_acc
           (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) cv_acc
                 (cv_if (cv_ispair (cv_snd cv_v))
                    (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
                       (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
                          (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv_if (cv_lt (cv$Num 11) (cv_fst (cv_snd (cv_snd cv_v))))
                                (cv_if (cv_lt (cv$Num 13) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                   (cv_if (cv_lt (cv$Num 12) (cv_fst (cv_snd (cv_snd cv_v))))
                                      (cv_APPEND
                                         (cv_if
                                            (cv_if (cv_eq (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv$Num 32))
                                               (cv_sub (cv$Num 1)
                                                  (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                     (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))
                                            (cv$Pair
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0)) cv_acc)
                                      (cv_APPEND
                                         (cv_if
                                            (cv_if (cv_eq (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv$Num 32))
                                               (cv_sub (cv$Num 1)
                                                  (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                               (cv$Num 0))
                                            (cv$Pair
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                               (cv$Num 0)) (cv$Num 0)) cv_acc))) cv_acc)
                             (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                   (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                      (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) cv_acc (cv$Num 0)))))) cv_acc)
                       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv_v)))
                          (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                             (cv_if (cv_lt (cv$Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                                (cv_if (cv_lt (cv$Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                                   (cv_if (cv_lt (cv$Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                                      (cv_APPEND
                                         (cv_APPEND
                                            (cv_if (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                               (cv$Num 0)
                                               (cv$Pair
                                                  (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                  (cv$Num 0)))
                                            (cv_if
                                               (cv_sub (cv$Num 1)
                                                  (cv_eq (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                               (cv$Pair
                                                  (cv$Pair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)) (cv$Num 0))) cv_acc)
                                      (cv_APPEND
                                         (cv_if
                                            (cv_eq (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                            (cv$Num 0)
                                            (cv$Pair
                                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) (cv$Num 0))) cv_acc)) cv_acc) cv_acc)
                             (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) cv_acc
                                   (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) cv_acc (cv$Num 0))))) cv_acc)) cv_acc)) cv_acc)))) cv_acc -/
def cv_get_forced_x64 (cv_v cv_acc : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
      cv_acc
    else
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
              cv_acc
            else
              cv_get_forced_x64 (cv_fst (cv_snd (cv_snd cv_v))) cv_acc
          else
            cv_get_forced_x64
              (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              (cv_get_forced_x64 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) cv_acc)
        else
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
              cv_get_forced_x64 (cv_fst (cv_snd cv_v)) (cv_get_forced_x64 (cv_snd (cv_snd cv_v)) cv_acc)
            else
              if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                              cv_get_forced_x64
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                (cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc)
                            else
                              cv.Num 0
                          else
                            cv.Num 0
                        else
                          cv_get_forced_x64 (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) cv_acc
                      else
                        cv.Num 0
                    else
                      cv.Num 0
                  else
                    cv.Num 0
                else
                  cv.Num 0
              else
                cv_acc
          else
            cv_get_forced_x64 (cv_snd cv_v) cv_acc
      else
        cv_if
          (cv_lt (cv.Num 3) (cv_fst cv_v))
          cv_acc
          (cv_if
            (cv_lt (cv.Num 1) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 2) (cv_fst cv_v))
              cv_acc
              (cv_if
                (cv_ispair (cv_snd cv_v))
                (cv_if
                  (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v)))
                  (cv_if
                    (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v)))
                    (cv_if
                      (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_if
                        (cv_lt (cv.Num 11) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_if
                          (cv_lt (cv.Num 13) (cv_fst (cv_snd (cv_snd cv_v))))
                          cv_acc
                          (cv_if
                            (cv_lt (cv.Num 12) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_APPEND
                              (cv_if
                                (cv_if
                                  (cv_eq (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) (cv.Num 32))
                                  (cv_sub
                                    (cv.Num 1)
                                    (cv_eq
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv.Num 0))
                                (cv.Pair
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0))
                                (cv.Num 0))
                              cv_acc)
                            (cv_APPEND
                              (cv_if
                                (cv_if
                                  (cv_eq (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) (cv.Num 32))
                                  (cv_sub
                                    (cv.Num 1)
                                    (cv_eq
                                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv.Num 0))
                                (cv.Pair
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0))
                                (cv.Num 0))
                              cv_acc)))
                        cv_acc)
                      (cv_if
                        (cv_lt (cv.Num 3) (cv_fst (cv_snd (cv_snd cv_v))))
                        cv_acc
                        (cv_if
                          (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                          cv_acc
                          (cv_if
                            (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                            cv_acc
                            (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) cv_acc (cv.Num 0))))))
                    cv_acc)
                  (cv_if
                    (cv_lt (cv.Num 1) (cv_fst (cv_snd cv_v)))
                    (cv_if
                      (cv_lt (cv.Num 4) (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_if
                        (cv_lt (cv.Num 6) (cv_fst (cv_snd (cv_snd cv_v))))
                        (cv_if
                          (cv_lt (cv.Num 7) (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_if
                            (cv_lt (cv.Num 8) (cv_fst (cv_snd (cv_snd cv_v))))
                            (cv_APPEND
                              (cv_APPEND
                                (cv_if
                                  (cv_eq
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0)
                                  (cv.Pair
                                    (cv.Pair
                                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv.Num 0)))
                                (cv_if
                                  (cv_sub
                                    (cv.Num 1)
                                    (cv_eq
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv.Pair
                                    (cv.Pair
                                      (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                    (cv.Num 0))
                                  (cv.Num 0)))
                              cv_acc)
                            (cv_APPEND
                              (cv_if
                                (cv_eq
                                  (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                  (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                (cv.Num 0)
                                (cv.Pair
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv.Num 0)))
                              cv_acc))
                          cv_acc)
                        cv_acc)
                      (cv_if
                        (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                        cv_acc
                        (cv_if
                          (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                          cv_acc
                          (cv_if (cv_ispair (cv_snd (cv_snd cv_v))) cv_acc (cv.Num 0)))))
                    cv_acc))
                cv_acc))
            cv_acc)
  else
    cv_acc
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_word_alloc_inlogic_x64 cv_prog cv_col_opt =
(let
   cv0 = cv_word_alloc_get_clash_tree (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv_prog (cv$Num 0);
   cv1 = cv_get_forced_x64 cv_prog (cv$Num 0)
 in
   cv_word_alloc_oracle_colour_ok (cv$Num 9) cv_col_opt cv0 cv_prog cv1) -/
def cv_word_alloc_inlogic_x64 (cv_prog cv_col_opt : cv) : cv :=
  let cv2 := backend_word_cv.cv_word_alloc_get_clash_tree
      (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
      cv_prog
      (cv.Num 0)
  let cv3 := cv_get_forced_x64 cv_prog (cv.Num 0)
  backend_word_cv.cv_word_alloc_oracle_colour_ok (cv.Num 9) cv_col_opt cv2 cv_prog cv3

/- HOL4: cv_inst_select_exp_x64 cv_bits cv_tar cv_temp cv_v =
cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
  (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
           (let
              cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)));
              cv1 = cv_inst_select_exp_x64 cv_bits (cv_add cv_temp (cv$Num 1)) (cv_add cv_temp (cv$Num 1)) (cv_snd (cv_snd (cv_snd cv_v)))
            in
              cv$Pair (cv$Num 9)
                (cv$Pair cv0
                   (cv$Pair (cv$Num 9)
                      (cv$Pair cv1
                         (cv$Pair (cv$Num 2)
                            (cv$Pair (cv$Num 2)
                               (cv$Pair (cv$Num 1)
                                  (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 0) (cv_add cv_temp (cv$Num 1)))))))))))))
           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
              (let
                 cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)));
                 cv1 = cv_inst_select_exp_x64 cv_bits (cv_add cv_temp (cv$Num 1)) (cv_add cv_temp (cv$Num 1)) (cv_snd (cv_snd (cv_snd cv_v)))
               in
                 cv$Pair (cv$Num 9)
                   (cv$Pair cv0
                      (cv$Pair (cv$Num 9)
                         (cv$Pair cv1
                            (cv$Pair (cv$Num 2)
                               (cv$Pair (cv$Num 2)
                                  (cv$Pair (cv$Num 1)
                                     (cv$Pair (cv_fst (cv_snd cv_v))
                                        (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 0) (cv_add cv_temp (cv$Num 1)))))))))))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                 (let
                    cv0 = cv_abs (cv_word_simp_int_unsigned cv_bits (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                  in
                    cv_if (cv_sub cv_bits cv0)
                      (let
                         cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                       in
                         cv_if (cv_sub cv0 (cv$Num 0))
                           (cv$Pair (cv$Num 9)
                              (cv$Pair cv1
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 1)
                                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 1) cv0)))))))))
                           (cv$Pair (cv$Num 9) (cv$Pair cv1 (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_tar cv_temp) (cv$Num 0)))))))
                      (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair cv_tar (cv$Num 0))))) (cv$Num 0))))
        (cv_if (cv_ispair (cv_snd (cv_snd cv_v)))
           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv$Num 0)
                 (cv_if (cv_word_inst_is_Lookup_CurrHeap (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                    (let
                       cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                     in
                       cv$Pair (cv$Num 9) (cv$Pair cv0 (cv$Pair (cv$Num 19) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv_tar cv_temp)))))
                    (cv_if
                       (cv_if (cv_word_inst_is_Lookup_CurrHeap (cv_fst (cv_snd (cv_snd cv_v))))
                          (cv_sub (cv$Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 1))) (cv$Num 0))
                       (let
                          cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                        in
                          cv$Pair (cv$Num 9) (cv$Pair cv0 (cv$Pair (cv$Num 19) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair cv_tar cv_temp)))))
                       (let
                          cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                        in
                          cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                            (let
                               cv1 =
                                 cv_inst_select_exp_x64 cv_bits (cv_add cv_temp (cv$Num 1)) (cv_add cv_temp (cv$Num 1))
                                   (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                             in
                               cv$Pair (cv$Num 9)
                                 (cv$Pair cv0
                                    (cv$Pair (cv$Num 9)
                                       (cv$Pair cv1
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 0)
                                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                                      (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 0) (cv_add cv_temp (cv$Num 1)))))))))))))
                            (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                               (let
                                  cv1 =
                                    cv_inst_select_exp_x64 cv_bits (cv_add cv_temp (cv$Num 1)) (cv_add cv_temp (cv$Num 1))
                                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                in
                                  cv$Pair (cv$Num 9)
                                    (cv$Pair cv0
                                       (cv$Pair (cv$Num 9)
                                          (cv$Pair cv1
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 0)
                                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                                         (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 0) (cv_add cv_temp (cv$Num 1)))))))))))))
                               (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                                  (cv_if
                                     (cv_if
                                        (cv_if (cv_int_lt (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_int_neg (cv$Num 2147483648)))
                                           (cv$Num 0) (cv$Num 1))
                                        (cv_if (cv_int_lt (cv$Num 2147483647) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0) (cv$Num 1))
                                        (cv$Num 0))
                                     (cv$Pair (cv$Num 9)
                                        (cv$Pair cv0
                                           (cv$Pair (cv$Num 2)
                                              (cv$Pair (cv$Num 2)
                                                 (cv$Pair (cv$Num 0)
                                                    (cv$Pair (cv_fst (cv_snd cv_v))
                                                       (cv$Pair cv_tar
                                                          (cv$Pair cv_temp (cv$Pair (cv$Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                                     (cv_if
                                        (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0))
                                           (cv_if
                                              (cv_if (cv_int_lt (cv$Num 2147483648) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) (cv$Num 0)
                                                 (cv$Num 1))
                                              (cv_if (cv_int_lt (cv$Num 2147483647) (cv_int_neg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                                 (cv$Num 0) (cv$Num 1)) (cv$Num 0)) (cv$Num 0))
                                        (cv$Pair (cv$Num 9)
                                           (cv$Pair cv0
                                              (cv$Pair (cv$Num 2)
                                                 (cv$Pair (cv$Num 2)
                                                    (cv$Pair (cv$Num 0)
                                                       (cv$Pair (cv$Num 1)
                                                          (cv$Pair cv_tar
                                                             (cv$Pair cv_temp
                                                                (cv$Pair (cv$Num 1) (cv_int_neg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                                        (let
                                           cv1 =
                                             cv$Pair (cv$Num 2)
                                               (cv$Pair (cv$Num 1)
                                                  (cv$Pair (cv_add cv_temp (cv$Num 1)) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                         in
                                           cv$Pair (cv$Num 9)
                                             (cv$Pair cv0
                                                (cv$Pair (cv$Num 9)
                                                   (cv$Pair cv1
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 2)
                                                            (cv$Pair (cv$Num 0)
                                                               (cv$Pair (cv_fst (cv_snd cv_v))
                                                                  (cv$Pair cv_tar (cv$Pair cv_temp (cv$Pair (cv$Num 0) (cv_add cv_temp (cv$Num 1)))))))))))))))
                                  (cv$Num 0))))))) (cv$Num 0)) (cv$Num 0)))
     (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_snd cv_v)))
        (cv_if (cv_lt (cv$Num 3) (cv_fst (cv_snd cv_v)))
           (cv_if (cv_lt (cv$Num 4) (cv_fst (cv_snd cv_v)))
              (let
                 cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
               in
                 cv$Pair (cv$Num 9)
                   (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
              (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd (cv_snd cv_v))))
                 (let
                    cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                  in
                    cv$Pair (cv$Num 9)
                      (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
                 (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd (cv_snd cv_v))))
                    (let
                       cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                     in
                       cv$Pair (cv$Num 9)
                         (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
                    (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_v))))
                       (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                             (let
                                cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                              in
                                cv$Pair (cv$Num 9)
                                  (cv$Pair cv0
                                     (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
                             (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                (let
                                   cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                                 in
                                   cv$Pair (cv$Num 9)
                                     (cv$Pair cv0
                                        (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
                                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                   (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                      (let
                                         cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                                       in
                                         cv$Pair (cv$Num 9)
                                           (cv$Pair cv0
                                              (cv$Pair (cv$Num 2)
                                                 (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
                                      (cv_if
                                         (cv_asm_int_offset_ok (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                            (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                                         (let
                                            cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                                          in
                                            cv$Pair (cv$Num 9)
                                              (cv$Pair cv0
                                                 (cv$Pair (cv$Num 2)
                                                    (cv$Pair (cv$Num 3)
                                                       (cv$Pair (cv$Num 0)
                                                          (cv$Pair cv_tar (cv$Pair cv_temp (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
                                         (let
                                            cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                                          in
                                            cv$Pair (cv$Num 9)
                                              (cv$Pair cv0
                                                 (cv$Pair (cv$Num 2)
                                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))))
                                   (cv$Num 0))))
                          (let
                             cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                           in
                             cv$Pair (cv$Num 9)
                               (cv$Pair cv0
                                  (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0)))))))))
                       (let
                          cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                        in
                          cv$Pair (cv$Num 9)
                            (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))))))
           (let
              cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
            in
              cv$Pair (cv$Num 9)
                (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0)))))))))
        (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv_v)))
           (let
              cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
            in
              cv$Pair (cv$Num 9)
                (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
           (cv_if (cv_ispair (cv_snd cv_v))
              (let
                 cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
               in
                 cv$Pair (cv$Num 9)
                   (cv$Pair cv0 (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 0) (cv$Pair cv_tar (cv$Pair cv_temp (cv$Num 0))))))))
              (cv$Num 0)))))
  (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v))
     (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v)) (cv$Pair (cv$Num 4) (cv$Pair cv_tar (cv_snd cv_v)))
        (cv$Pair (cv$Num 1) (cv$Pair (cv$Num 0) (cv$Pair (cv$Pair cv_tar (cv_snd cv_v)) (cv$Num 0)))))
     (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 2) (cv$Pair (cv$Num 1) (cv$Pair cv_tar (cv_snd cv_v)))) (cv$Num 0))) -/
def cv_inst_select_exp_x64 (cv_bits cv_tar cv_temp cv_v : cv) : cv :=
  if h : c2b (cv_lt (cv.Num 2) (cv_fst cv_v)) then
    if h : c2b (cv_lt (cv.Num 3) (cv_fst cv_v)) then
      if h : c2b (cv_lt (cv.Num 4) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) then
          let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
          let cv5 := cv_inst_select_exp_x64 cv_bits (cv_add cv_temp (cv.Num 1)) (cv_add cv_temp (cv.Num 1)) (cv_snd (cv_snd (cv_snd cv_v)))
          cv.Pair
            (cv.Num 9)
            (cv.Pair
              cv4
              (cv.Pair
                (cv.Num 9)
                (cv.Pair
                  cv5
                  (cv.Pair
                    (cv.Num 2)
                    (cv.Pair
                      (cv.Num 2)
                      (cv.Pair
                        (cv.Num 1)
                        (cv.Pair
                          (cv_fst (cv_snd cv_v))
                          (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 0) (cv_add cv_temp (cv.Num 1))))))))))))
        else
          if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) then
            let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
            let cv5 := cv_inst_select_exp_x64
                cv_bits
                (cv_add cv_temp (cv.Num 1))
                (cv_add cv_temp (cv.Num 1))
                (cv_snd (cv_snd (cv_snd cv_v)))
            cv.Pair
              (cv.Num 9)
              (cv.Pair
                cv4
                (cv.Pair
                  (cv.Num 9)
                  (cv.Pair
                    cv5
                    (cv.Pair
                      (cv.Num 2)
                      (cv.Pair
                        (cv.Num 2)
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_fst (cv_snd cv_v))
                            (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 0) (cv_add cv_temp (cv.Num 1))))))))))))
          else
            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
              let cv4 := cv_abs (backend_word_cv.cv_word_simp_int_unsigned cv_bits (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
              if h : c2b (cv_sub cv_bits cv4) then
                let cv5 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                cv_if
                  (cv_sub cv4 (cv.Num 0))
                  (cv.Pair
                    (cv.Num 9)
                    (cv.Pair
                      cv5
                      (cv.Pair
                        (cv.Num 2)
                        (cv.Pair
                          (cv.Num 2)
                          (cv.Pair
                            (cv.Num 1)
                            (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 1) cv4)))))))))
                  (cv.Pair
                    (cv.Num 9)
                    (cv.Pair cv5 (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_tar cv_temp) (cv.Num 0))))))
              else
                cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair cv_tar (cv.Num 0)))
            else
              cv.Num 0
      else
        if h : c2b (cv_ispair (cv_snd (cv_snd cv_v))) then
          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
            if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
              cv.Num 0
            else
              if h : c2b (backend_cv.cv_word_inst_is_Lookup_CurrHeap (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) then
                let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                cv.Pair (cv.Num 9) (cv.Pair cv4 (cv.Pair (cv.Num 19) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv_tar cv_temp))))
              else
                if h : c2b (cv_if
                      (backend_cv.cv_word_inst_is_Lookup_CurrHeap (cv_fst (cv_snd (cv_snd cv_v))))
                      (cv_sub (cv.Num 1) (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 1)))
                      (cv.Num 0)) then
                  let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                  cv.Pair (cv.Num 9) (cv.Pair cv4 (cv.Pair (cv.Num 19) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair cv_tar cv_temp))))
                else
                  let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv_v)))
                  if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) then
                    let cv5 := cv_inst_select_exp_x64
                        cv_bits
                        (cv_add cv_temp (cv.Num 1))
                        (cv_add cv_temp (cv.Num 1))
                        (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 9)
                          (cv.Pair
                            cv5
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 0)
                                  (cv.Pair
                                    (cv_fst (cv_snd cv_v))
                                    (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 0) (cv_add cv_temp (cv.Num 1))))))))))))
                  else
                    if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))) then
                      let cv5 := cv_inst_select_exp_x64
                          cv_bits
                          (cv_add cv_temp (cv.Num 1))
                          (cv_add cv_temp (cv.Num 1))
                          (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 9)
                            (cv.Pair
                              cv5
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv_fst (cv_snd cv_v))
                                      (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 0) (cv_add cv_temp (cv.Num 1))))))))))))
                    else
                      cv_if
                        (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_if
                          (cv_if
                            (cv_if
                              (cv_int_lt (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))) (cv_int_neg (cv.Num 2147483648)))
                              (cv.Num 0)
                              (cv.Num 1))
                            (cv_if
                              (cv_int_lt (cv.Num 2147483647) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                              (cv.Num 0)
                              (cv.Num 1))
                            (cv.Num 0))
                          (cv.Pair
                            (cv.Num 9)
                            (cv.Pair
                              cv4
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv_fst (cv_snd cv_v))
                                      (cv.Pair
                                        cv_tar
                                        (cv.Pair cv_temp (cv.Pair (cv.Num 1) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))))))))))
                          (cv_if
                            (cv_if
                              (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0))
                              (cv_if
                                (cv_if
                                  (cv_int_lt (cv.Num 2147483648) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))))
                                  (cv.Num 0)
                                  (cv.Num 1))
                                (cv_if
                                  (cv_int_lt (cv.Num 2147483647) (cv_int_neg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                                  (cv.Num 0)
                                  (cv.Num 1))
                                (cv.Num 0))
                              (cv.Num 0))
                            (cv.Pair
                              (cv.Num 9)
                              (cv.Pair
                                cv4
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Num 1)
                                        (cv.Pair
                                          cv_tar
                                          (cv.Pair
                                            cv_temp
                                            (cv.Pair (cv.Num 1) (cv_int_neg (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))))))))))
                            (let cv5 := cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 1)
                                  (cv.Pair (cv_add cv_temp (cv.Num 1)) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))))))
                             cv.Pair
                               (cv.Num 9)
                               (cv.Pair
                                 cv4
                                 (cv.Pair
                                   (cv.Num 9)
                                   (cv.Pair
                                     cv5
                                     (cv.Pair
                                       (cv.Num 2)
                                       (cv.Pair
                                         (cv.Num 2)
                                         (cv.Pair
                                           (cv.Num 0)
                                           (cv.Pair
                                             (cv_fst (cv_snd cv_v))
                                             (cv.Pair cv_tar (cv.Pair cv_temp (cv.Pair (cv.Num 0) (cv_add cv_temp (cv.Num 1)))))))))))))))
                        (cv.Num 0)
          else
            cv.Num 0
        else
          cv.Num 0
    else
      if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_snd cv_v))) then
        if h : c2b (cv_lt (cv.Num 3) (cv_fst (cv_snd cv_v))) then
          if h : c2b (cv_lt (cv.Num 4) (cv_fst (cv_snd cv_v))) then
            let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
            cv.Pair
              (cv.Num 9)
              (cv.Pair
                cv4
                (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
          else
            if h : c2b (cv_lt (cv.Num 1) (cv_fst (cv_snd (cv_snd cv_v)))) then
              let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
              cv.Pair
                (cv.Num 9)
                (cv.Pair
                  cv4
                  (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
            else
              if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd (cv_snd cv_v)))) then
                let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                cv.Pair
                  (cv.Num 9)
                  (cv.Pair
                    cv4
                    (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
              else
                if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd cv_v)))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                    if h : c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                      let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
                    else
                      if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                        let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                        cv.Pair
                          (cv.Num 9)
                          (cv.Pair
                            cv4
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
                      else
                        if h : c2b (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                            let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                            cv.Pair
                              (cv.Num 9)
                              (cv.Pair
                                cv4
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
                          else
                            if h : c2b (backend_cv.cv_asm_int_offset_ok
                                  (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                  (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                              let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                              cv.Pair
                                (cv.Num 9)
                                (cv.Pair
                                  cv4
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv.Num 3)
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          cv_tar
                                          (cv.Pair cv_temp (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
                            else
                              let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                              cv.Pair
                                (cv.Num 9)
                                (cv.Pair
                                  cv4
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
                        else
                          cv.Num 0
                  else
                    let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 2)
                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
                else
                  let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
                  cv.Pair
                    (cv.Num 9)
                    (cv.Pair
                      cv4
                      (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
        else
          let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
          cv.Pair
            (cv.Num 9)
            (cv.Pair
              cv4
              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
      else
        if h : c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv_v))) then
          let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
          cv.Pair
            (cv.Num 9)
            (cv.Pair
              cv4
              (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
        else
          if h : c2b (cv_ispair (cv_snd cv_v)) then
            let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_snd cv_v)
            cv.Pair
              (cv.Num 9)
              (cv.Pair
                cv4
                (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 0) (cv.Pair cv_tar (cv.Pair cv_temp (cv.Num 0)))))))
          else
            cv.Num 0
  else
    cv_if
      (cv_lt (cv.Num 0) (cv_fst cv_v))
      (cv_if
        (cv_lt (cv.Num 1) (cv_fst cv_v))
        (cv.Pair (cv.Num 4) (cv.Pair cv_tar (cv_snd cv_v)))
        (cv.Pair (cv.Num 1) (cv.Pair (cv.Num 0) (cv.Pair (cv.Pair cv_tar (cv_snd cv_v)) (cv.Num 0)))))
      (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 2) (cv.Pair (cv.Num 1) (cv.Pair cv_tar (cv_snd cv_v)))) (cv.Num 0))
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_inst_select_x64 cv_bits cv_temp cv_v =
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
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
                 (let
                    cv0 = cv_word_inst_flatten_exp (cv_word_inst_pull_exp (cv_snd (cv_snd (cv_snd cv_v))))
                  in
                    cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
                      (cv_if (cv_lt (cv$Num 3) (cv_fst cv0))
                         (cv_if (cv_lt (cv$Num 4) (cv_fst cv0))
                            (let
                               cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                             in
                               cv$Pair (cv$Num 9)
                                 (cv$Pair cv1
                                    (cv$Pair (cv$Num 24)
                                       (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                               (let
                                  cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                in
                                  cv$Pair (cv$Num 9)
                                    (cv$Pair cv1
                                       (cv$Pair (cv$Num 24)
                                          (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                                  (let
                                     cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                   in
                                     cv$Pair (cv$Num 9)
                                       (cv$Pair cv1
                                          (cv$Pair (cv$Num 24)
                                             (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                           (let
                                              cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                            in
                                              cv$Pair (cv$Num 9)
                                                (cv$Pair cv1
                                                   (cv$Pair (cv$Num 24)
                                                      (cv$Pair (cv_fst (cv_snd cv_v))
                                                         (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                              (let
                                                 cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                               in
                                                 cv$Pair (cv$Num 9)
                                                   (cv$Pair cv1
                                                      (cv$Pair (cv$Num 24)
                                                         (cv$Pair (cv_fst (cv_snd cv_v))
                                                            (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                                              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                    (let
                                                       cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                                     in
                                                       cv$Pair (cv$Num 9)
                                                         (cv$Pair cv1
                                                            (cv$Pair (cv$Num 24)
                                                               (cv$Pair (cv_fst (cv_snd cv_v))
                                                                  (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                                                    (cv_if
                                                       (cv_if
                                                          (cv_if
                                                             (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 0)) (cv$Num 1)
                                                                (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 4)))
                                                             (cv_asm_int_offset_ok (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                                                (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)) (cv$Num 1)
                                                          (cv_if
                                                             (cv_if
                                                                (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 3)) (cv$Num 1)
                                                                   (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 7)))
                                                                (cv_asm_int_offset_ok (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                                                   (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)) (cv$Num 1)
                                                             (cv_if
                                                                (cv_if
                                                                   (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 2)) (cv$Num 1)
                                                                      (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 6)))
                                                                   (cv_asm_int_offset_ok
                                                                      (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                                                      (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)) (cv$Num 1)
                                                                (cv_if
                                                                   (cv_if (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 1)) (cv$Num 1)
                                                                      (cv_eq (cv_fst (cv_snd cv_v)) (cv$Num 5)))
                                                                   (cv_asm_int_offset_ok
                                                                      (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                                                      (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0)))))
                                                       (let
                                                          cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv0)))
                                                        in
                                                          cv$Pair (cv$Num 9)
                                                            (cv$Pair cv1
                                                               (cv$Pair (cv$Num 24)
                                                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                                                                        (cv$Pair (cv$Num 4)
                                                                           (cv$Pair (cv$Num 0)
                                                                              (cv$Pair (cv$Pair (cv$Num 1) cv_temp)
                                                                                 (cv$Pair
                                                                                    (cv$Pair (cv$Num 0)
                                                                                       (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))) (cv$Num 0))))))))))
                                                       (let
                                                          cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                                        in
                                                          cv$Pair (cv$Num 9)
                                                            (cv$Pair cv1
                                                               (cv$Pair (cv$Num 24)
                                                                  (cv$Pair (cv_fst (cv_snd cv_v))
                                                                     (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))))
                                                 (cv$Num 0))))
                                        (let
                                           cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                         in
                                           cv$Pair (cv$Num 9)
                                             (cv$Pair cv1
                                                (cv$Pair (cv$Num 24)
                                                   (cv$Pair (cv_fst (cv_snd cv_v))
                                                      (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp)))))))
                                     (let
                                        cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                      in
                                        cv$Pair (cv$Num 9)
                                          (cv$Pair cv1
                                             (cv$Pair (cv$Num 24)
                                                (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))))))
                         (let
                            cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                          in
                            cv$Pair (cv$Num 9)
                              (cv$Pair cv1
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp)))))))
                      (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                         (let
                            cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                          in
                            cv$Pair (cv$Num 9)
                              (cv$Pair cv1
                                 (cv$Pair (cv$Num 24)
                                    (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                         (cv_if (cv_ispair cv0)
                            (let
                               cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                             in
                               cv$Pair (cv$Num 9)
                                 (cv$Pair cv1
                                    (cv$Pair (cv$Num 24)
                                       (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv$Num 1) cv_temp))))))
                            (cv$Num 0)))))
              (cv$Pair (cv$Num 23)
                 (cv$Pair (cv_fst (cv_snd cv_v))
                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                             (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
           (cv_if (cv_lt (cv$Num 20) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 21) (cv_fst cv_v)) (cv$Pair (cv$Num 22) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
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
                 (cv$Pair (cv$Num 19) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
                 (cv$Pair (cv$Num 17) (cv_snd cv_v))) (cv$Pair (cv$Num 16) (cv_snd cv_v)))
           (cv_if (cv_lt (cv$Num 13) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 14) (cv_fst cv_v)) (cv$Pair (cv$Num 15) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                 (cv$Pair (cv$Num 14) (cv_snd cv_v)))
              (cv$Pair (cv$Num 13)
                 (cv$Pair (cv_fst (cv_snd cv_v))
                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
     (cv_if (cv_lt (cv$Num 6) (cv_fst cv_v))
        (cv_if (cv_lt (cv$Num 9) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 10) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 11) (cv_fst cv_v)) (cv$Pair (cv$Num 12) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
                 (cv$Pair (cv$Num 11)
                    (cv$Pair (cv_fst (cv_snd cv_v))
                       (cv$Pair (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v)))))))
              (cv$Pair (cv$Num 10)
                 (cv$Pair (cv_fst (cv_snd cv_v))
                    (cv$Pair (cv_fst (cv_snd (cv_snd cv_v)))
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                          (cv$Pair (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                             (cv_inst_select_x64 cv_bits cv_temp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
           (cv_if (cv_lt (cv$Num 7) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 8) (cv_fst cv_v))
                 (cv$Pair (cv$Num 9)
                    (cv$Pair (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd cv_v))) (cv_inst_select_x64 cv_bits cv_temp (cv_snd (cv_snd cv_v)))))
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
                                             (cv$Pair (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))) (cv$Num 0)) (cv$Num 0))
                              (cv$Num 0)) (cv$Num 0)) (cv$Num 0);
                    cv1 =
                      cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                           (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))
                              (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                 (cv$Pair (cv$Num 1)
                                    (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                                       (cv$Pair
                                          (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                             (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))) (cv$Num 0)) (cv$Num 0))
                           (cv$Num 0)) (cv$Num 0)
                  in
                    cv$Pair (cv$Num 8) (cv$Pair cv0 (cv$Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv1)))))
              (cv$Pair (cv$Num 7) (cv_inst_select_x64 cv_bits cv_temp (cv_snd cv_v)))))
        (cv_if (cv_lt (cv$Num 3) (cv_fst cv_v))
           (cv_if (cv_lt (cv$Num 4) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 5) (cv_fst cv_v))
                 (let
                    cv0 = cv_word_inst_flatten_exp (cv_word_inst_pull_exp (cv_fst (cv_snd cv_v)))
                  in
                    cv_if (cv_lt (cv$Num 2) (cv_fst cv0))
                      (cv_if (cv_lt (cv$Num 3) (cv_fst cv0))
                         (cv_if (cv_lt (cv$Num 4) (cv_fst cv0))
                            (let
                               cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                             in
                               cv$Pair (cv$Num 9)
                                 (cv$Pair cv1
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0)))
                               (let
                                  cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                in
                                  cv$Pair (cv$Num 9)
                                    (cv$Pair cv1
                                       (cv$Pair (cv$Num 2)
                                          (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                               (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
                                  (let
                                     cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                   in
                                     cv$Pair (cv$Num 9)
                                       (cv$Pair cv1
                                          (cv$Pair (cv$Num 2)
                                             (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                                  (cv_if (cv_ispair (cv_snd (cv_snd cv0)))
                                     (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv0))))
                                        (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                           (let
                                              cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                            in
                                              cv$Pair (cv$Num 9)
                                                (cv$Pair cv1
                                                   (cv$Pair (cv$Num 2)
                                                      (cv$Pair (cv$Num 3)
                                                         (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                                           (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                              (let
                                                 cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                               in
                                                 cv$Pair (cv$Num 9)
                                                   (cv$Pair cv1
                                                      (cv$Pair (cv$Num 2)
                                                         (cv$Pair (cv$Num 3)
                                                            (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                                              (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv0)))))
                                                 (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv0)))))
                                                    (let
                                                       cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                                     in
                                                       cv$Pair (cv$Num 9)
                                                         (cv$Pair cv1
                                                            (cv$Pair (cv$Num 2)
                                                               (cv$Pair (cv$Num 3)
                                                                  (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                                                    (cv_if
                                                       (cv_asm_int_offset_ok (cv$Pair (cv_int_neg (cv$Num 2147483648)) (cv$Num 2147483647))
                                                          (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))
                                                       (let
                                                          cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv0)))
                                                        in
                                                          cv$Pair (cv$Num 9)
                                                            (cv$Pair cv1
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 4)
                                                                        (cv$Pair (cv_snd (cv_snd cv_v))
                                                                           (cv$Pair cv_temp (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv0))))))))))))
                                                       (let
                                                          cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                                        in
                                                          cv$Pair (cv$Num 9)
                                                            (cv$Pair cv1
                                                               (cv$Pair (cv$Num 2)
                                                                  (cv$Pair (cv$Num 3)
                                                                     (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))))
                                                 (cv$Num 0))))
                                        (let
                                           cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                         in
                                           cv$Pair (cv$Num 9)
                                             (cv$Pair cv1
                                                (cv$Pair (cv$Num 2)
                                                   (cv$Pair (cv$Num 3)
                                                      (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0)))))))))
                                     (let
                                        cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                                      in
                                        cv$Pair (cv$Num 9)
                                          (cv$Pair cv1
                                             (cv$Pair (cv$Num 2)
                                                (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))))))
                         (let
                            cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                          in
                            cv$Pair (cv$Num 9)
                              (cv$Pair cv1
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0)))))))))
                      (cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                         (let
                            cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                          in
                            cv$Pair (cv$Num 9)
                              (cv$Pair cv1
                                 (cv$Pair (cv$Num 2)
                                    (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                         (cv_if (cv_ispair cv0)
                            (let
                               cv1 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv0
                             in
                               cv$Pair (cv$Num 9)
                                 (cv$Pair cv1
                                    (cv$Pair (cv$Num 2)
                                       (cv$Pair (cv$Num 3) (cv$Pair (cv$Num 4) (cv$Pair (cv_snd (cv_snd cv_v)) (cv$Pair cv_temp (cv$Num 0))))))))
                            (cv$Num 0))))
                 (let
                    cv0 = cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_word_inst_flatten_exp (cv_word_inst_pull_exp (cv_snd (cv_snd cv_v))))
                  in
                    cv$Pair (cv$Num 9) (cv$Pair cv0 (cv$Pair (cv$Num 5) (cv$Pair (cv_fst (cv_snd cv_v)) (cv$Pair (cv$Num 1) cv_temp))))))
              (cv$Pair (cv$Num 4) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
           (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
              (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v))
                 (cv_inst_select_exp_x64 cv_bits (cv_fst (cv_snd cv_v)) cv_temp
                    (cv_word_inst_flatten_exp (cv_word_inst_pull_exp (cv_snd (cv_snd cv_v))))) (cv$Pair (cv$Num 2) (cv_snd cv_v)))
              (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))))) (cv_if (cv_lt (cv$Num 0) cv_v) (cv$Num 18) (cv$Num 0)) -/
def cv_inst_select_x64 (cv_bits cv_temp cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_lt (cv.Num 12) (cv_fst cv_v)) then
      cv_if
        (cv_lt (cv.Num 19) (cv_fst cv_v))
        (cv_if
          (cv_lt (cv.Num 22) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 23) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 24) (cv_fst cv_v))
              (cv.Pair
                (cv.Num 25)
                (cv.Pair
                  (cv_fst (cv_snd cv_v))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
              (let cv3 := backend_word_cv.cv_word_inst_flatten_exp (backend_word_cv.cv_word_inst_pull_exp (cv_snd (cv_snd (cv_snd cv_v))))
               cv_if
                 (cv_lt (cv.Num 2) (cv_fst cv3))
                 (cv_if
                   (cv_lt (cv.Num 3) (cv_fst cv3))
                   (cv_if
                     (cv_lt (cv.Num 4) (cv_fst cv3))
                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 24)
                            (cv.Pair
                              (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                     (cv_if
                       (cv_lt (cv.Num 1) (cv_fst (cv_snd cv3)))
                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                        cv.Pair
                          (cv.Num 9)
                          (cv.Pair
                            cv4
                            (cv.Pair
                              (cv.Num 24)
                              (cv.Pair
                                (cv_fst (cv_snd cv_v))
                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                       (cv_if
                         (cv_lt (cv.Num 0) (cv_fst (cv_snd cv3)))
                         (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                          cv.Pair
                            (cv.Num 9)
                            (cv.Pair
                              cv4
                              (cv.Pair
                                (cv.Num 24)
                                (cv.Pair
                                  (cv_fst (cv_snd cv_v))
                                  (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                         (cv_if
                           (cv_ispair (cv_snd (cv_snd cv3)))
                           (cv_if
                             (cv_ispair (cv_snd (cv_snd (cv_snd cv3))))
                             (cv_if
                               (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                               (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                cv.Pair
                                  (cv.Num 9)
                                  (cv.Pair
                                    cv4
                                    (cv.Pair
                                      (cv.Num 24)
                                      (cv.Pair
                                        (cv_fst (cv_snd cv_v))
                                        (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                               (cv_if
                                 (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                 (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                  cv.Pair
                                    (cv.Num 9)
                                    (cv.Pair
                                      cv4
                                      (cv.Pair
                                        (cv.Num 24)
                                        (cv.Pair
                                          (cv_fst (cv_snd cv_v))
                                          (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                                 (cv_if
                                   (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv3)))))
                                   (cv_if
                                     (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv3)))))
                                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                      cv.Pair
                                        (cv.Num 9)
                                        (cv.Pair
                                          cv4
                                          (cv.Pair
                                            (cv.Num 24)
                                            (cv.Pair
                                              (cv_fst (cv_snd cv_v))
                                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                                     (cv_if
                                       (cv_if
                                         (cv_if
                                           (cv_if
                                             (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 0))
                                             (cv.Num 1)
                                             (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 4)))
                                           (backend_cv.cv_asm_int_offset_ok
                                             (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                             (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                           (cv.Num 0))
                                         (cv.Num 1)
                                         (cv_if
                                           (cv_if
                                             (cv_if
                                               (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 3))
                                               (cv.Num 1)
                                               (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 7)))
                                             (backend_cv.cv_asm_int_offset_ok
                                               (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                               (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                             (cv.Num 0))
                                           (cv.Num 1)
                                           (cv_if
                                             (cv_if
                                               (cv_if
                                                 (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 2))
                                                 (cv.Num 1)
                                                 (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 6)))
                                               (backend_cv.cv_asm_int_offset_ok
                                                 (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                                 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                               (cv.Num 0))
                                             (cv.Num 1)
                                             (cv_if
                                               (cv_if
                                                 (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 1))
                                                 (cv.Num 1)
                                                 (cv_eq (cv_fst (cv_snd cv_v)) (cv.Num 5)))
                                               (backend_cv.cv_asm_int_offset_ok
                                                 (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                                 (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                               (cv.Num 0)))))
                                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv3)))
                                        cv.Pair
                                          (cv.Num 9)
                                          (cv.Pair
                                            cv4
                                            (cv.Pair
                                              (cv.Num 24)
                                              (cv.Pair
                                                (cv_fst (cv_snd cv_v))
                                                (cv.Pair
                                                  (cv_fst (cv_snd (cv_snd cv_v)))
                                                  (cv.Pair
                                                    (cv.Num 4)
                                                    (cv.Pair
                                                      (cv.Num 0)
                                                      (cv.Pair
                                                        (cv.Pair (cv.Num 1) cv_temp)
                                                        (cv.Pair
                                                          (cv.Pair (cv.Num 0) (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                                          (cv.Num 0))))))))))
                                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                        cv.Pair
                                          (cv.Num 9)
                                          (cv.Pair
                                            cv4
                                            (cv.Pair
                                              (cv.Num 24)
                                              (cv.Pair
                                                (cv_fst (cv_snd cv_v))
                                                (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))))
                                   (cv.Num 0))))
                             (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                              cv.Pair
                                (cv.Num 9)
                                (cv.Pair
                                  cv4
                                  (cv.Pair
                                    (cv.Num 24)
                                    (cv.Pair
                                      (cv_fst (cv_snd cv_v))
                                      (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp)))))))
                           (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                            cv.Pair
                              (cv.Num 9)
                              (cv.Pair
                                cv4
                                (cv.Pair
                                  (cv.Num 24)
                                  (cv.Pair
                                    (cv_fst (cv_snd cv_v))
                                    (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))))))
                   (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 24)
                          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp)))))))
                 (cv_if
                   (cv_lt (cv.Num 0) (cv_fst cv3))
                   (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 24)
                          (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                   (cv_if
                     (cv_ispair cv3)
                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 24)
                            (cv.Pair
                              (cv_fst (cv_snd cv_v))
                              (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv.Num 1) cv_temp))))))
                     (cv.Num 0)))))
            (cv.Pair
              (cv.Num 23)
              (cv.Pair
                (cv_fst (cv_snd cv_v))
                (cv.Pair
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                        (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
          (cv_if
            (cv_lt (cv.Num 20) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 21) (cv_fst cv_v))
              (cv.Pair (cv.Num 22) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv.Pair
                (cv.Num 21)
                (cv.Pair
                  (cv_fst (cv_snd cv_v))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd cv_v)))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))
                        (cv.Pair
                          (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))))
            (cv.Pair (cv.Num 20) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))))
        (cv_if
          (cv_lt (cv.Num 15) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 16) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 17) (cv_fst cv_v))
              (cv.Pair
                (cv.Num 19)
                (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd (cv_snd (cv_snd cv_v))))))
              (cv.Pair (cv.Num 17) (cv_snd cv_v)))
            (cv.Pair (cv.Num 16) (cv_snd cv_v)))
          (cv_if
            (cv_lt (cv.Num 13) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 14) (cv_fst cv_v))
              (cv.Pair (cv.Num 15) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
              (cv.Pair (cv.Num 14) (cv_snd cv_v)))
            (cv.Pair
              (cv.Num 13)
              (cv.Pair
                (cv_fst (cv_snd cv_v))
                (cv.Pair
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))))
    else
      if h : c2b (cv_lt (cv.Num 6) (cv_fst cv_v)) then
        if h : c2b (cv_lt (cv.Num 9) (cv_fst cv_v)) then
          if h : c2b (cv_lt (cv.Num 10) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 11) (cv_fst cv_v)) then
              cv.Pair (cv.Num 12) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))
            else
              cv.Pair
                (cv.Num 11)
                (cv.Pair
                  (cv_fst (cv_snd cv_v))
                  (cv.Pair (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd cv_v)))) (cv_snd (cv_snd (cv_snd cv_v)))))
          else
            cv.Pair
              (cv.Num 10)
              (cv.Pair
                (cv_fst (cv_snd cv_v))
                (cv.Pair
                  (cv_fst (cv_snd (cv_snd cv_v)))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd (cv_snd cv_v))))
                    (cv.Pair
                      (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                      (cv_inst_select_x64 cv_bits cv_temp (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))))
        else
          if h : c2b (cv_lt (cv.Num 7) (cv_fst cv_v)) then
            if h : c2b (cv_lt (cv.Num 8) (cv_fst cv_v)) then
              cv.Pair
                (cv.Num 9)
                (cv.Pair
                  (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd cv_v)))
                  (cv_inst_select_x64 cv_bits cv_temp (cv_snd (cv_snd cv_v))))
            else
              let cv3 := if h : c2b (cv_ispair (cv_fst (cv_snd cv_v))) then
                  if h : c2b (cv_ispair (cv_snd (cv_fst (cv_snd cv_v)))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))) then
                        if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v))))))) then
                          cv.Pair
                            (cv.Num 1)
                            (cv.Pair
                              (cv_fst (cv_snd (cv_fst (cv_snd cv_v))))
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))
                                (cv.Pair
                                  (cv_inst_select_x64 cv_bits cv_temp (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                  (cv.Pair
                                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst (cv_snd cv_v)))))))))))
                        else
                          cv.Num 0
                      else
                        cv.Num 0
                    else
                      cv.Num 0
                  else
                    cv.Num 0
                else
                  cv.Num 0
              let cv4 := if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))) then
                  if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))) then
                    if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))) then
                      if h : c2b (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))) then
                        cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))
                            (cv.Pair
                              (cv_inst_select_x64
                                cv_bits
                                cv_temp
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                              (cv.Pair
                                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v))))))))
                                (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_v)))))))))))
                      else
                        cv.Num 0
                    else
                      cv.Num 0
                  else
                    cv.Num 0
                else
                  cv.Num 0
              cv.Pair
                (cv.Num 8)
                (cv.Pair cv3 (cv.Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv.Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_v)))) cv4)))
          else
            cv.Pair (cv.Num 7) (cv_inst_select_x64 cv_bits cv_temp (cv_snd cv_v))
      else
        cv_if
          (cv_lt (cv.Num 3) (cv_fst cv_v))
          (cv_if
            (cv_lt (cv.Num 4) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 5) (cv_fst cv_v))
              (let cv3 := backend_word_cv.cv_word_inst_flatten_exp (backend_word_cv.cv_word_inst_pull_exp (cv_fst (cv_snd cv_v)))
               cv_if
                 (cv_lt (cv.Num 2) (cv_fst cv3))
                 (cv_if
                   (cv_lt (cv.Num 3) (cv_fst cv3))
                   (cv_if
                     (cv_lt (cv.Num 4) (cv_fst cv3))
                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 3)
                              (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                     (cv_if
                       (cv_lt (cv.Num 1) (cv_fst (cv_snd cv3)))
                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                        cv.Pair
                          (cv.Num 9)
                          (cv.Pair
                            cv4
                            (cv.Pair
                              (cv.Num 2)
                              (cv.Pair
                                (cv.Num 3)
                                (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                       (cv_if
                         (cv_lt (cv.Num 0) (cv_fst (cv_snd cv3)))
                         (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                          cv.Pair
                            (cv.Num 9)
                            (cv.Pair
                              cv4
                              (cv.Pair
                                (cv.Num 2)
                                (cv.Pair
                                  (cv.Num 3)
                                  (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                         (cv_if
                           (cv_ispair (cv_snd (cv_snd cv3)))
                           (cv_if
                             (cv_ispair (cv_snd (cv_snd (cv_snd cv3))))
                             (cv_if
                               (cv_lt (cv.Num 2) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                               (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                cv.Pair
                                  (cv.Num 9)
                                  (cv.Pair
                                    cv4
                                    (cv.Pair
                                      (cv.Num 2)
                                      (cv.Pair
                                        (cv.Num 3)
                                        (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                               (cv_if
                                 (cv_lt (cv.Num 0) (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                 (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                  cv.Pair
                                    (cv.Num 9)
                                    (cv.Pair
                                      cv4
                                      (cv.Pair
                                        (cv.Num 2)
                                        (cv.Pair
                                          (cv.Num 3)
                                          (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                                 (cv_if
                                   (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd cv3)))))
                                   (cv_if
                                     (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv3)))))
                                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                      cv.Pair
                                        (cv.Num 9)
                                        (cv.Pair
                                          cv4
                                          (cv.Pair
                                            (cv.Num 2)
                                            (cv.Pair
                                              (cv.Num 3)
                                              (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                                     (cv_if
                                       (backend_cv.cv_asm_int_offset_ok
                                         (cv.Pair (cv_int_neg (cv.Num 2147483648)) (cv.Num 2147483647))
                                         (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))
                                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp (cv_fst (cv_snd (cv_snd cv3)))
                                        cv.Pair
                                          (cv.Num 9)
                                          (cv.Pair
                                            cv4
                                            (cv.Pair
                                              (cv.Num 2)
                                              (cv.Pair
                                                (cv.Num 3)
                                                (cv.Pair
                                                  (cv.Num 4)
                                                  (cv.Pair
                                                    (cv_snd (cv_snd cv_v))
                                                    (cv.Pair cv_temp (cv_snd (cv_fst (cv_snd (cv_snd (cv_snd cv3))))))))))))
                                       (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                                        cv.Pair
                                          (cv.Num 9)
                                          (cv.Pair
                                            cv4
                                            (cv.Pair
                                              (cv.Num 2)
                                              (cv.Pair
                                                (cv.Num 3)
                                                (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))))
                                   (cv.Num 0))))
                             (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                              cv.Pair
                                (cv.Num 9)
                                (cv.Pair
                                  cv4
                                  (cv.Pair
                                    (cv.Num 2)
                                    (cv.Pair
                                      (cv.Num 3)
                                      (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0)))))))))
                           (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                            cv.Pair
                              (cv.Num 9)
                              (cv.Pair
                                cv4
                                (cv.Pair
                                  (cv.Num 2)
                                  (cv.Pair
                                    (cv.Num 3)
                                    (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))))))
                   (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 2)
                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0)))))))))
                 (cv_if
                   (cv_lt (cv.Num 0) (cv_fst cv3))
                   (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                    cv.Pair
                      (cv.Num 9)
                      (cv.Pair
                        cv4
                        (cv.Pair
                          (cv.Num 2)
                          (cv.Pair (cv.Num 3) (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                   (cv_if
                     (cv_ispair cv3)
                     (let cv4 := cv_inst_select_exp_x64 cv_bits cv_temp cv_temp cv3
                      cv.Pair
                        (cv.Num 9)
                        (cv.Pair
                          cv4
                          (cv.Pair
                            (cv.Num 2)
                            (cv.Pair
                              (cv.Num 3)
                              (cv.Pair (cv.Num 4) (cv.Pair (cv_snd (cv_snd cv_v)) (cv.Pair cv_temp (cv.Num 0))))))))
                     (cv.Num 0))))
              (let cv3 := cv_inst_select_exp_x64
                  cv_bits
                  cv_temp
                  cv_temp
                  (backend_word_cv.cv_word_inst_flatten_exp (backend_word_cv.cv_word_inst_pull_exp (cv_snd (cv_snd cv_v))))
               cv.Pair (cv.Num 9) (cv.Pair cv3 (cv.Pair (cv.Num 5) (cv.Pair (cv_fst (cv_snd cv_v)) (cv.Pair (cv.Num 1) cv_temp))))))
            (cv.Pair (cv.Num 4) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
          (cv_if
            (cv_lt (cv.Num 1) (cv_fst cv_v))
            (cv_if
              (cv_lt (cv.Num 2) (cv_fst cv_v))
              (cv_inst_select_exp_x64
                cv_bits
                (cv_fst (cv_snd cv_v))
                cv_temp
                (backend_word_cv.cv_word_inst_flatten_exp (backend_word_cv.cv_word_inst_pull_exp (cv_snd (cv_snd cv_v)))))
              (cv.Pair (cv.Num 2) (cv_snd cv_v)))
            (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v)))))
  else
    cv_if (cv_lt (cv.Num 0) cv_v) (cv.Num 18) (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_each_inlogic_x64 cv_v =
cv_if (cv_ispair cv_v)
  (cv_if (cv_ispair (cv_fst cv_v))
     (cv_if (cv_ispair (cv_fst (cv_fst cv_v)))
        (cv_if (cv_ispair (cv_snd (cv_fst (cv_fst cv_v))))
           (cv_if (cv_ispair (cv_snd (cv_snd (cv_fst (cv_fst cv_v)))))
              (let
                 cv0 =
                   cv_word_simp_compile_exp (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst cv_v)))));
                 cv1 = cv_add (cv_wordLang_max_var (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv0) (cv$Num 1);
                 cv2 = cv_inst_select_x64 (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv1 cv0;
                 cv3 =
                   cv_word_alloc_full_ssa_cc_trans (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) (cv_fst (cv_snd (cv_fst (cv_fst cv_v)))) cv2;
                 cv4 = cv_word_alloc_remove_dead_prog (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv3;
                 cv5 = cv_word_cse_word_common_subexp_elim cv4;
                 cv6 = cv_word_copy_copy_prop cv5;
                 cv7 = cv_word_inst_three_to_two_reg_prog (cv$Num 1) cv6;
                 cv8 = cv_word_unreach_remove_unreach cv7;
                 cv9 = cv_word_alloc_remove_dead_prog (cv_asm_arch_width_bits (cv_arch_wordsize (cv$Num 5))) cv8;
                 cv10 = cv_word_alloc_inlogic_x64 cv9 (cv_snd (cv_fst cv_v))
               in
                 cv_if (cv_ispair cv10)
                   (let
                      cv11 = cv_each_inlogic_x64 (cv_snd cv_v)
                    in
                      cv_if (cv_ispair cv11)
                        (cv$Pair (cv$Num 1)
                           (cv$Pair
                              (cv$Pair (cv_fst (cv_fst (cv_fst cv_v)))
                                 (cv$Pair (cv_fst (cv_snd (cv_fst (cv_fst cv_v))))
                                    (cv$Pair (cv_word_remove_remove_must_terminate (cv_snd cv10)) (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv_v))))))))
                              (cv_snd cv11))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Num 0)) (cv$Pair (cv$Num 1) (cv$Num 0)) -/
def cv_each_inlogic_x64 (cv_v : cv) : cv :=
  if h : c2b (cv_ispair cv_v) then
    if h : c2b (cv_ispair (cv_fst cv_v)) then
      if h : c2b (cv_ispair (cv_fst (cv_fst cv_v))) then
        if h : c2b (cv_ispair (cv_snd (cv_fst (cv_fst cv_v)))) then
          if h : c2b (cv_ispair (cv_snd (cv_snd (cv_fst (cv_fst cv_v))))) then
            let cv1 := backend_word_cv.cv_word_simp_compile_exp
                (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
                (cv_fst (cv_snd (cv_snd (cv_fst (cv_fst cv_v)))))
            let cv2 := cv_add
                (backend_word_cv.cv_wordLang_max_var (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) cv1)
                (cv.Num 1)
            let cv3 := cv_inst_select_x64 (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) cv2 cv1
            let cv4 := backend_word_cv.cv_word_alloc_full_ssa_cc_trans
                (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5)))
                (cv_fst (cv_snd (cv_fst (cv_fst cv_v))))
                cv3
            let cv5 := backend_word_cv.cv_word_alloc_remove_dead_prog (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) cv4
            let cv6 := backend_cv.cv_word_cse_word_common_subexp_elim cv5
            let cv7 := backend_cv.cv_word_copy_copy_prop cv6
            let cv8 := backend_cv.cv_word_inst_three_to_two_reg_prog (cv.Num 1) cv7
            let cv9 := backend_cv.cv_word_unreach_remove_unreach cv8
            let cv10 := backend_word_cv.cv_word_alloc_remove_dead_prog (backend_cv.cv_asm_arch_width_bits (cv_arch_wordsize (cv.Num 5))) cv9
            let cv11 := cv_word_alloc_inlogic_x64 cv10 (cv_snd (cv_fst cv_v))
            if h : c2b (cv_ispair cv11) then
              let cv12 := cv_each_inlogic_x64 (cv_snd cv_v)
              cv_if
                (cv_ispair cv12)
                (cv.Pair
                  (cv.Num 1)
                  (cv.Pair
                    (cv.Pair
                      (cv_fst (cv_fst (cv_fst cv_v)))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_fst (cv_fst cv_v))))
                        (cv.Pair
                          (backend_word_cv.cv_word_remove_remove_must_terminate (cv_snd cv11))
                          (cv_snd (cv_snd (cv_snd (cv_fst (cv_fst cv_v))))))))
                    (cv_snd cv12)))
                (cv.Num 0)
            else
              cv.Num 0
          else
            cv.Num 0
        else
          cv.Num 0
      else
        cv.Num 0
    else
      cv.Num 0
  else
    cv.Pair (cv.Num 1) (cv.Num 0)
termination_by sizeOf cv_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_word_to_word_inlogic_x64 cv_word_conf cv_progs =
(let
   cv0 = cv_word_to_word_next_n_oracle (cv_LENGTH cv_progs) (cv_word_to_word_recordtype.config.seldef.col_oracle cv_word_conf)
 in
   cv_if (cv_ispair cv0)
     (let
        cv1 = cv_ZIP (cv$Pair cv_progs (cv_fst cv0));
        cv2 = cv_each_inlogic_x64 cv1
      in
        cv_if (cv_ispair cv2) (cv$Pair (cv$Num 1) (cv$Pair (cv_snd cv0) (cv_snd cv2))) (cv$Num 0)) (cv$Num 0)) -/
def cv_word_to_word_inlogic_x64 (cv_word_conf cv_progs : cv) : cv :=
  let cv2 := backend_cv.cv_word_to_word_next_n_oracle
      (cv_LENGTH cv_progs)
      (backend_cv.cv_word_to_word_recordtype.config.seldef.col_oracle cv_word_conf)
  cv_if
    (cv_ispair cv2)
    (let cv3 := cv_ZIP (cv.Pair cv_progs (cv_fst cv2))
     let cv4 := cv_each_inlogic_x64 cv3
     cv_if (cv_ispair cv4) (cv.Pair (cv.Num 1) (cv.Pair (cv_snd cv2) (cv_snd cv4))) (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_from_word_0_x64 cv_v =
cv_if (cv_ispair cv_v)
  (let
     cv0 = cv_word_to_word_inlogic_x64 (cv_backend_recordtype.config.seldef.word_to_word_conf (cv_fst cv_v)) (cv_snd cv_v)
   in
     cv_if (cv_ispair cv0)
       (cv_if (cv_ispair (cv_snd cv0))
          (let
             cv1 =
               cv_if (cv_ispair (cv_fst cv_v))
                 (cv$Pair (cv_fst (cv_fst cv_v))
                    (cv$Pair (cv_fst (cv_snd (cv_fst cv_v)))
                       (cv$Pair (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                          (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                             (cv$Pair
                                (cv_if (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                   (cv$Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv_fst (cv_snd cv0))) (cv$Num 0))
                                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))
                                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))
                                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))))
                                            (cv$Pair
                                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))))
                                               (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))))))))))))))
                 (cv$Num 0)
           in
             cv_from_word_x64 cv1 (cv_snd (cv_snd cv0))) (cv$Num 0)) (cv$Num 0)) (cv$Num 0) -/
def cv_from_word_0_x64 (cv_v : cv) : cv :=
  cv_if
    (cv_ispair cv_v)
    (let cv1 := cv_word_to_word_inlogic_x64 (backend_cv.cv_backend_recordtype.config.seldef.word_to_word_conf (cv_fst cv_v)) (cv_snd cv_v)
     cv_if
       (cv_ispair cv1)
       (cv_if
         (cv_ispair (cv_snd cv1))
         (let cv2 := cv_if
             (cv_ispair (cv_fst cv_v))
             (cv.Pair
               (cv_fst (cv_fst cv_v))
               (cv.Pair
                 (cv_fst (cv_snd (cv_fst cv_v)))
                 (cv.Pair
                   (cv_fst (cv_snd (cv_snd (cv_fst cv_v))))
                   (cv.Pair
                     (cv_fst (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))
                     (cv.Pair
                       (cv_if
                         (cv_ispair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                         (cv.Pair (cv_fst (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))) (cv_fst (cv_snd cv1)))
                         (cv.Num 0))
                       (cv.Pair
                         (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))
                         (cv.Pair
                           (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))
                           (cv.Pair
                             (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))
                             (cv.Pair
                               (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v))))))))))
                               (cv.Pair
                                 (cv_fst
                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))))
                                 (cv_snd
                                   (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_fst cv_v)))))))))))))))))))))
             (cv.Num 0)
          cv_from_word_x64 cv2 (cv_snd (cv_snd cv1)))
         (cv.Num 0))
       (cv.Num 0))
    (cv.Num 0)

/- HOL4: cv_genlist_0_lam_____Bignum_locat cv_x_v cv_x_i =
cv_if (cv_lt (cv$Num 0) cv_x_v)
  (let
     cv0 = cv_sub cv_x_v (cv$Num 1)
   in
     cv$Pair
       (cv$Pair (cv_add cv_x_i (cv$Num 45))
          (cv$Pair (cv$Num 0)
             (cv$Pair (cv$Num 95)
                (cv$Pair (cv$Num 66)
                   (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 103) (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 109) (cv$Num 0))))))))))
       (cv_genlist_0_lam_____Bignum_locat cv0 (cv_add cv_x_i (cv$Num 1)))) (cv$Num 0) -/
def cv_genlist_0_lam_____Bignum_locat (cv_x_v cv_x_i : cv) : cv :=
  if h : c2b (cv_lt (cv.Num 0) cv_x_v) then
    let cv2 := cv_sub cv_x_v (cv.Num 1)
    cv.Pair
      (cv.Pair
        (cv_add cv_x_i (cv.Num 45))
        (cv.Pair
          (cv.Num 0)
          (cv.Pair
            (cv.Num 95)
            (cv.Pair
              (cv.Num 66)
              (cv.Pair
                (cv.Num 105)
                (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 109) (cv.Num 0))))))))))
      (cv_genlist_0_lam_____Bignum_locat cv2 (cv_add cv_x_i (cv.Num 1)))
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_stub_names cv_v =
cv_APPEND
  (cv$Pair
     (cv$Pair (cv$Num 7)
        (cv$Pair (cv$Num 0)
           (cv$Pair (cv$Num 95)
              (cv$Pair (cv$Num 70)
                 (cv$Pair (cv$Num 114)
                    (cv$Pair (cv$Num 111)
                       (cv$Pair (cv$Num 109) (cv$Pair (cv$Num 76) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Num 0))))))))))))
     (cv$Pair
        (cv$Pair (cv$Num 8)
           (cv$Pair (cv$Num 0)
              (cv$Pair (cv$Num 95)
                 (cv$Pair (cv$Num 70)
                    (cv$Pair (cv$Num 114)
                       (cv$Pair (cv$Num 111)
                          (cv$Pair (cv$Num 109)
                             (cv$Pair (cv$Num 76)
                                (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 115) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 49) (cv$Num 0)))))))))))))
        (cv$Pair
           (cv$Pair (cv$Num 9)
              (cv$Pair (cv$Num 0)
                 (cv$Pair (cv$Num 95)
                    (cv$Pair (cv$Num 82)
                       (cv$Pair (cv$Num 101)
                          (cv$Pair (cv$Num 102) (cv$Pair (cv$Num 66) (cv$Pair (cv$Num 121) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
           (cv$Pair
              (cv$Pair (cv$Num 10)
                 (cv$Pair (cv$Num 0)
                    (cv$Pair (cv$Num 95)
                       (cv$Pair (cv$Num 82)
                          (cv$Pair (cv$Num 101)
                             (cv$Pair (cv$Num 102)
                                (cv$Pair (cv$Num 65)
                                   (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 121) (cv$Num 0))))))))))))
              (cv$Pair
                 (cv$Pair (cv$Num 11)
                    (cv$Pair (cv$Num 0)
                       (cv$Pair (cv$Num 95)
                          (cv$Pair (cv$Num 82)
                             (cv$Pair (cv$Num 101)
                                (cv$Pair (cv$Num 112)
                                   (cv$Pair (cv$Num 108)
                                      (cv$Pair (cv$Num 105)
                                         (cv$Pair (cv$Num 99) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))))
                 (cv$Pair
                    (cv$Pair (cv$Num 12)
                       (cv$Pair (cv$Num 0)
                          (cv$Pair (cv$Num 95)
                             (cv$Pair (cv$Num 65)
                                (cv$Pair (cv$Num 110)
                                   (cv$Pair (cv$Num 121)
                                      (cv$Pair (cv$Num 65)
                                         (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 116) (cv$Pair (cv$Num 104) (cv$Num 0))))))))))))
                    (cv$Pair
                       (cv$Pair (cv$Num 13)
                          (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 65) (cv$Pair (cv$Num 100) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                       (cv$Pair
                          (cv$Pair (cv$Num 14)
                             (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 83) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 98) (cv$Num 0)))))))
                          (cv$Pair
                             (cv$Pair (cv$Num 15)
                                (cv$Pair (cv$Num 0)
                                   (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 108) (cv$Num 0)))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 16)
                                   (cv$Pair (cv$Num 0)
                                      (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 68) (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 17)
                                      (cv$Pair (cv$Num 0)
                                         (cv$Pair (cv$Num 95) (cv$Pair (cv$Num 77) (cv$Pair (cv$Num 111) (cv$Pair (cv$Num 100) (cv$Num 0)))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 18)
                                         (cv$Pair (cv$Num 0)
                                            (cv$Pair (cv$Num 95)
                                               (cv$Pair (cv$Num 67)
                                                  (cv$Pair (cv$Num 111)
                                                     (cv$Pair (cv$Num 109)
                                                        (cv$Pair (cv$Num 112)
                                                           (cv$Pair (cv$Num 97)
                                                              (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Pair (cv$Num 49) (cv$Num 0))))))))))))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 19)
                                            (cv$Pair (cv$Num 0)
                                               (cv$Pair (cv$Num 95)
                                                  (cv$Pair (cv$Num 67)
                                                     (cv$Pair (cv$Num 111)
                                                        (cv$Pair (cv$Num 109)
                                                           (cv$Pair (cv$Num 112)
                                                              (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 114) (cv$Pair (cv$Num 101) (cv$Num 0)))))))))))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 20)
                                               (cv$Pair (cv$Num 0)
                                                  (cv$Pair (cv$Num 95)
                                                     (cv$Pair (cv$Num 69)
                                                        (cv$Pair (cv$Num 113)
                                                           (cv$Pair (cv$Num 117)
                                                              (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 49) (cv$Num 0))))))))))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 21)
                                                  (cv$Pair (cv$Num 0)
                                                     (cv$Pair (cv$Num 95)
                                                        (cv$Pair (cv$Num 69)
                                                           (cv$Pair (cv$Num 113)
                                                              (cv$Pair (cv$Num 117) (cv$Pair (cv$Num 97) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 22)
                                                     (cv$Pair (cv$Num 0)
                                                        (cv$Pair (cv$Num 95)
                                                           (cv$Pair (cv$Num 76)
                                                              (cv$Pair (cv$Num 111)
                                                                 (cv$Pair (cv$Num 110)
                                                                    (cv$Pair (cv$Num 103)
                                                                       (cv$Pair (cv$Num 68)
                                                                          (cv$Pair (cv$Num 105)
                                                                             (cv$Pair (cv$Num 118) (cv$Pair (cv$Num 49) (cv$Num 0))))))))))))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 23)
                                                        (cv$Pair (cv$Num 0)
                                                           (cv$Pair (cv$Num 95)
                                                              (cv$Pair (cv$Num 76)
                                                                 (cv$Pair (cv$Num 111)
                                                                    (cv$Pair (cv$Num 110)
                                                                       (cv$Pair (cv$Num 103)
                                                                          (cv$Pair (cv$Num 68)
                                                                             (cv$Pair (cv$Num 105) (cv$Pair (cv$Num 118) (cv$Num 0)))))))))))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 29)
                                                           (cv$Pair (cv$Num 0)
                                                              (cv$Pair (cv$Num 95)
                                                                 (cv$Pair (cv$Num 73)
                                                                    (cv$Pair (cv$Num 110)
                                                                       (cv$Pair (cv$Num 115)
                                                                          (cv$Pair (cv$Num 116)
                                                                             (cv$Pair (cv$Num 97)
                                                                                (cv$Pair (cv$Num 108) (cv$Pair (cv$Num 108) (cv$Num 0)))))))))))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 30)
                                                              (cv$Pair (cv$Num 0)
                                                                 (cv$Pair (cv$Num 95)
                                                                    (cv$Pair (cv$Num 66)
                                                                       (cv$Pair (cv$Num 121)
                                                                          (cv$Pair (cv$Num 116)
                                                                             (cv$Pair (cv$Num 101)
                                                                                (cv$Pair (cv$Num 67)
                                                                                   (cv$Pair (cv$Num 111)
                                                                                      (cv$Pair (cv$Num 112)
                                                                                         (cv$Pair (cv$Num 121)
                                                                                            (cv$Pair (cv$Num 65)
                                                                                               (cv$Pair (cv$Num 108)
                                                                                                  (cv$Pair (cv$Num 105)
                                                                                                     (cv$Pair (cv$Num 103)
                                                                                                        (cv$Pair (cv$Num 110) (cv$Num 0)))))))))))))))))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 31)
                                                                 (cv$Pair (cv$Num 0)
                                                                    (cv$Pair (cv$Num 95)
                                                                       (cv$Pair (cv$Num 73)
                                                                          (cv$Pair (cv$Num 110)
                                                                             (cv$Pair (cv$Num 115)
                                                                                (cv$Pair (cv$Num 116)
                                                                                   (cv$Pair (cv$Num 97)
                                                                                      (cv$Pair (cv$Num 108)
                                                                                         (cv$Pair (cv$Num 108)
                                                                                            (cv$Pair (cv$Num 68)
                                                                                               (cv$Pair (cv$Num 97)
                                                                                                  (cv$Pair (cv$Num 116)
                                                                                                     (cv$Pair (cv$Num 97) (cv$Num 0)))))))))))))))
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 33)
                                                                    (cv$Pair (cv$Num 0)
                                                                       (cv$Pair (cv$Num 95)
                                                                          (cv$Pair (cv$Num 65)
                                                                             (cv$Pair (cv$Num 112)
                                                                                (cv$Pair (cv$Num 112)
                                                                                   (cv$Pair (cv$Num 101)
                                                                                      (cv$Pair (cv$Num 110) (cv$Pair (cv$Num 100) (cv$Num 0))))))))))
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 34)
                                                                       (cv$Pair (cv$Num 0)
                                                                          (cv$Pair (cv$Num 95)
                                                                             (cv$Pair (cv$Num 65)
                                                                                (cv$Pair (cv$Num 112)
                                                                                   (cv$Pair (cv$Num 112)
                                                                                      (cv$Pair (cv$Num 101)
                                                                                         (cv$Pair (cv$Num 110)
                                                                                            (cv$Pair (cv$Num 100)
                                                                                               (cv$Pair (cv$Num 77)
                                                                                                  (cv$Pair (cv$Num 97)
                                                                                                     (cv$Pair (cv$Num 105)
                                                                                                        (cv$Pair (cv$Num 110)
                                                                                                           (cv$Pair (cv$Num 76)
                                                                                                              (cv$Pair (cv$Num 111)
                                                                                                                 (cv$Pair (cv$Num 111)
                                                                                                                    (cv$Pair (cv$Num 112) (cv$Num 0))))))))))))))))))
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 35)
                                                                          (cv$Pair (cv$Num 0)
                                                                             (cv$Pair (cv$Num 95)
                                                                                (cv$Pair (cv$Num 65)
                                                                                   (cv$Pair (cv$Num 112)
                                                                                      (cv$Pair (cv$Num 112)
                                                                                         (cv$Pair (cv$Num 101)
                                                                                            (cv$Pair (cv$Num 110)
                                                                                               (cv$Pair (cv$Num 100)
                                                                                                  (cv$Pair (cv$Num 76)
                                                                                                     (cv$Pair (cv$Num 101)
                                                                                                        (cv$Pair (cv$Num 110)
                                                                                                           (cv$Pair (cv$Num 76)
                                                                                                              (cv$Pair (cv$Num 111)
                                                                                                                 (cv$Pair (cv$Num 111)
                                                                                                                    (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))))))))
                                                                       (cv$Pair
                                                                          (cv$Pair (cv$Num 36)
                                                                             (cv$Pair (cv$Num 0)
                                                                                (cv$Pair (cv$Num 95)
                                                                                   (cv$Pair (cv$Num 88)
                                                                                      (cv$Pair (cv$Num 111)
                                                                                         (cv$Pair (cv$Num 114)
                                                                                            (cv$Pair (cv$Num 76)
                                                                                               (cv$Pair (cv$Num 111)
                                                                                                  (cv$Pair (cv$Num 111)
                                                                                                     (cv$Pair (cv$Num 112) (cv$Num 0)))))))))))
                                                                          (cv$Pair
                                                                             (cv$Pair (cv$Num 37)
                                                                                (cv$Pair (cv$Num 0)
                                                                                   (cv$Pair (cv$Num 95)
                                                                                      (cv$Pair (cv$Num 83)
                                                                                         (cv$Pair (cv$Num 109)
                                                                                            (cv$Pair (cv$Num 97)
                                                                                               (cv$Pair (cv$Num 108)
                                                                                                  (cv$Pair (cv$Num 108)
                                                                                                     (cv$Pair (cv$Num 110)
                                                                                                        (cv$Pair (cv$Num 117)
                                                                                                           (cv$Pair (cv$Num 109)
                                                                                                              (cv$Pair (cv$Num 68)
                                                                                                                 (cv$Pair (cv$Num 105)
                                                                                                                    (cv$Pair (cv$Num 118)
                                                                                                                       (cv$Pair (cv$Num 77)
                                                                                                                          (cv$Pair (cv$Num 111)
                                                                                                                             (cv$Pair (cv$Num 100)
                                                                                                                                (cv$Num 0))))))))))))))))))
                                                                             (cv$Pair
                                                                                (cv$Pair (cv$Num 38)
                                                                                   (cv$Pair (cv$Num 0)
                                                                                      (cv$Pair (cv$Num 95)
                                                                                         (cv$Pair (cv$Num 83)
                                                                                            (cv$Pair (cv$Num 116)
                                                                                               (cv$Pair (cv$Num 114)
                                                                                                  (cv$Pair (cv$Num 105)
                                                                                                     (cv$Pair (cv$Num 110)
                                                                                                        (cv$Pair (cv$Num 103)
                                                                                                           (cv$Pair (cv$Num 67)
                                                                                                              (cv$Pair (cv$Num 109)
                                                                                                                 (cv$Pair (cv$Num 112)
                                                                                                                    (cv$Pair (cv$Num 76)
                                                                                                                       (cv$Pair (cv$Num 111)
                                                                                                                          (cv$Pair (cv$Num 111)
                                                                                                                             (cv$Pair (cv$Num 112)
                                                                                                                                (cv$Num 0)))))))))))))))))
                                                                                (cv$Pair
                                                                                   (cv$Pair (cv$Num 39)
                                                                                      (cv$Pair (cv$Num 0)
                                                                                         (cv$Pair (cv$Num 95)
                                                                                            (cv$Pair (cv$Num 83)
                                                                                               (cv$Pair (cv$Num 99)
                                                                                                  (cv$Pair (cv$Num 97)
                                                                                                     (cv$Pair (cv$Num 110)
                                                                                                        (cv$Pair (cv$Num 69)
                                                                                                           (cv$Pair (cv$Num 113) (cv$Num 0))))))))))
                                                                                   (cv$Pair
                                                                                      (cv$Pair (cv$Num 40)
                                                                                         (cv$Pair (cv$Num 0)
                                                                                            (cv$Pair (cv$Num 95)
                                                                                               (cv$Pair (cv$Num 83)
                                                                                                  (cv$Pair (cv$Num 99)
                                                                                                     (cv$Pair (cv$Num 97)
                                                                                                        (cv$Pair (cv$Num 110)
                                                                                                           (cv$Pair (cv$Num 78)
                                                                                                              (cv$Pair (cv$Num 101)
                                                                                                                 (cv$Pair (cv$Num 113) (cv$Num 0)))))))))))
                                                                                      (cv$Pair
                                                                                         (cv$Pair (cv$Num 24)
                                                                                            (cv$Pair (cv$Num 0)
                                                                                               (cv$Pair (cv$Num 95)
                                                                                                  (cv$Pair (cv$Num 77)
                                                                                                     (cv$Pair (cv$Num 101)
                                                                                                        (cv$Pair (cv$Num 109)
                                                                                                           (cv$Pair (cv$Num 67)
                                                                                                              (cv$Pair (cv$Num 111)
                                                                                                                 (cv$Pair (cv$Num 112)
                                                                                                                    (cv$Pair (cv$Num 121) (cv$Num 0)))))))))))
                                                                                         (cv$Pair
                                                                                            (cv$Pair (cv$Num 25)
                                                                                               (cv$Pair (cv$Num 0)
                                                                                                  (cv$Pair (cv$Num 95)
                                                                                                     (cv$Pair (cv$Num 66)
                                                                                                        (cv$Pair (cv$Num 121)
                                                                                                           (cv$Pair (cv$Num 116)
                                                                                                              (cv$Pair (cv$Num 101)
                                                                                                                 (cv$Pair (cv$Num 67)
                                                                                                                    (cv$Pair (cv$Num 111)
                                                                                                                       (cv$Pair (cv$Num 112)
                                                                                                                          (cv$Pair (cv$Num 121)
                                                                                                                             (cv$Num 0))))))))))))
                                                                                            (cv$Pair
                                                                                               (cv$Pair (cv$Num 26)
                                                                                                  (cv$Pair (cv$Num 0)
                                                                                                     (cv$Pair (cv$Num 95)
                                                                                                        (cv$Pair (cv$Num 66)
                                                                                                           (cv$Pair (cv$Num 121)
                                                                                                              (cv$Pair (cv$Num 116)
                                                                                                                 (cv$Pair (cv$Num 101)
                                                                                                                    (cv$Pair (cv$Num 67)
                                                                                                                       (cv$Pair (cv$Num 111)
                                                                                                                          (cv$Pair (cv$Num 112)
                                                                                                                             (cv$Pair (cv$Num 121)
                                                                                                                                (cv$Pair (cv$Num 65)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 100)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 100)
                                                                                                                                         (cv$Num 0)))))))))))))))
                                                                                               (cv$Pair
                                                                                                  (cv$Pair (cv$Num 27)
                                                                                                     (cv$Pair (cv$Num 0)
                                                                                                        (cv$Pair (cv$Num 95)
                                                                                                           (cv$Pair (cv$Num 66)
                                                                                                              (cv$Pair (cv$Num 121)
                                                                                                                 (cv$Pair (cv$Num 116)
                                                                                                                    (cv$Pair (cv$Num 101)
                                                                                                                       (cv$Pair (cv$Num 67)
                                                                                                                          (cv$Pair (cv$Num 111)
                                                                                                                             (cv$Pair (cv$Num 112)
                                                                                                                                (cv$Pair (cv$Num 121)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 83)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 117)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num 98)
                                                                                                                                            (cv$Num 0)))))))))))))))
                                                                                                  (cv$Pair
                                                                                                     (cv$Pair (cv$Num 28)
                                                                                                        (cv$Pair (cv$Num 0)
                                                                                                           (cv$Pair (cv$Num 95)
                                                                                                              (cv$Pair (cv$Num 66)
                                                                                                                 (cv$Pair (cv$Num 121)
                                                                                                                    (cv$Pair (cv$Num 116)
                                                                                                                       (cv$Pair (cv$Num 101)
                                                                                                                          (cv$Pair (cv$Num 67)
                                                                                                                             (cv$Pair (cv$Num 111)
                                                                                                                                (cv$Pair (cv$Num 112)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 121)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 78)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num
                                                                                                                                               101)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  119)
                                                                                                                                               (cv$Num
                                                                                                                                                  0)))))))))))))))
                                                                                                     (cv$Pair
                                                                                                        (cv$Pair (cv$Num 41)
                                                                                                           (cv$Pair (cv$Num 0)
                                                                                                              (cv$Pair (cv$Num 95)
                                                                                                                 (cv$Pair (cv$Num 87)
                                                                                                                    (cv$Pair (cv$Num 111)
                                                                                                                       (cv$Pair (cv$Num 114)
                                                                                                                          (cv$Pair (cv$Num 100)
                                                                                                                             (cv$Pair (cv$Num 67)
                                                                                                                                (cv$Pair (cv$Num 111)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 112)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 121)
                                                                                                                                         (cv$Num 0))))))))))))
                                                                                                        (cv$Pair
                                                                                                           (cv$Pair (cv$Num 42)
                                                                                                              (cv$Pair (cv$Num 0)
                                                                                                                 (cv$Pair (cv$Num 95)
                                                                                                                    (cv$Pair (cv$Num 87)
                                                                                                                       (cv$Pair (cv$Num 111)
                                                                                                                          (cv$Pair (cv$Num 114)
                                                                                                                             (cv$Pair (cv$Num 100)
                                                                                                                                (cv$Pair (cv$Num 67)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 111)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 112)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num
                                                                                                                                               121)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  76)
                                                                                                                                               (cv$Pair
                                                                                                                                                  (cv$Num
                                                                                                                                                     111)
                                                                                                                                                  (cv$Pair
                                                                                                                                                     (cv$Num
                                                                                                                                                        111)
                                                                                                                                                     (cv$Pair
                                                                                                                                                        (cv$Num
                                                                                                                                                           112)
                                                                                                                                                        (cv$Num
                                                                                                                                                           0))))))))))))))))
                                                                                                           (cv$Pair
                                                                                                              (cv$Pair (cv$Num 43)
                                                                                                                 (cv$Pair (cv$Num 0)
                                                                                                                    (cv$Pair (cv$Num 95)
                                                                                                                       (cv$Pair (cv$Num 87)
                                                                                                                          (cv$Pair (cv$Num 111)
                                                                                                                             (cv$Pair (cv$Num 114)
                                                                                                                                (cv$Pair (cv$Num 100)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 67)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 111)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num
                                                                                                                                               112)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  121)
                                                                                                                                               (cv$Pair
                                                                                                                                                  (cv$Num
                                                                                                                                                     65)
                                                                                                                                                  (cv$Pair
                                                                                                                                                     (cv$Num
                                                                                                                                                        100)
                                                                                                                                                     (cv$Pair
                                                                                                                                                        (cv$Num
                                                                                                                                                           100)
                                                                                                                                                        (cv$Num
                                                                                                                                                           0)))))))))))))))
                                                                                                              (cv$Pair
                                                                                                                 (cv$Pair (cv$Num 44)
                                                                                                                    (cv$Pair (cv$Num 0)
                                                                                                                       (cv$Pair (cv$Num 95)
                                                                                                                          (cv$Pair (cv$Num 87)
                                                                                                                             (cv$Pair (cv$Num 111)
                                                                                                                                (cv$Pair (cv$Num 114)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 100)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 67)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num
                                                                                                                                               111)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  112)
                                                                                                                                               (cv$Pair
                                                                                                                                                  (cv$Num
                                                                                                                                                     121)
                                                                                                                                                  (cv$Pair
                                                                                                                                                     (cv$Num
                                                                                                                                                        83)
                                                                                                                                                     (cv$Pair
                                                                                                                                                        (cv$Num
                                                                                                                                                           117)
                                                                                                                                                        (cv$Pair
                                                                                                                                                           (cv$Num
                                                                                                                                                              98)
                                                                                                                                                           (cv$Num
                                                                                                                                                              0)))))))))))))))
                                                                                                                 (cv$Pair
                                                                                                                    (cv$Pair (cv$Num 32)
                                                                                                                       (cv$Pair (cv$Num 0)
                                                                                                                          (cv$Pair (cv$Num 95)
                                                                                                                             (cv$Pair (cv$Num 66)
                                                                                                                                (cv$Pair (cv$Num 121)
                                                                                                                                   (cv$Pair
                                                                                                                                      (cv$Num 116)
                                                                                                                                      (cv$Pair
                                                                                                                                         (cv$Num 101)
                                                                                                                                         (cv$Pair
                                                                                                                                            (cv$Num 67)
                                                                                                                                            (cv$Pair
                                                                                                                                               (cv$Num
                                                                                                                                                  111)
                                                                                                                                               (cv$Pair
                                                                                                                                                  (cv$Num
                                                                                                                                                     112)
                                                                                                                                                  (cv$Pair
                                                                                                                                                     (cv$Num
                                                                                                                                                        121)
                                                                                                                                                     (cv$Pair
                                                                                                                                                        (cv$Num
                                                                                                                                                           76)
                                                                                                                                                        (cv$Pair
                                                                                                                                                           (cv$Num
                                                                                                                                                              111)
                                                                                                                                                           (cv$Pair
                                                                                                                                                              (cv$Num
                                                                                                                                                                 111)
                                                                                                                                                              (cv$Pair
                                                                                                                                                                 (cv$Num
                                                                                                                                                                    112)
                                                                                                                                                                 (cv$Num
                                                                                                                                                                    0))))))))))))))))
                                                                                                                    (cv$Num 0)))))))))))))))))))))))))))))))))))))))
  (cv_genlist_0_lam_____Bignum_locat (cv$Num 23) (cv$Num 0)) -/
def cv_stub_names (cv_v : cv) : cv :=
  cv_APPEND
    (cv.Pair
      (cv.Pair
        (cv.Num 7)
        (cv.Pair
          (cv.Num 0)
          (cv.Pair
            (cv.Num 95)
            (cv.Pair
              (cv.Num 70)
              (cv.Pair
                (cv.Num 114)
                (cv.Pair
                  (cv.Num 111)
                  (cv.Pair
                    (cv.Num 109)
                    (cv.Pair (cv.Num 76) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Num 0))))))))))))
      (cv.Pair
        (cv.Pair
          (cv.Num 8)
          (cv.Pair
            (cv.Num 0)
            (cv.Pair
              (cv.Num 95)
              (cv.Pair
                (cv.Num 70)
                (cv.Pair
                  (cv.Num 114)
                  (cv.Pair
                    (cv.Num 111)
                    (cv.Pair
                      (cv.Num 109)
                      (cv.Pair
                        (cv.Num 76)
                        (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 115) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 49) (cv.Num 0)))))))))))))
        (cv.Pair
          (cv.Pair
            (cv.Num 9)
            (cv.Pair
              (cv.Num 0)
              (cv.Pair
                (cv.Num 95)
                (cv.Pair
                  (cv.Num 82)
                  (cv.Pair
                    (cv.Num 101)
                    (cv.Pair
                      (cv.Num 102)
                      (cv.Pair (cv.Num 66) (cv.Pair (cv.Num 121) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
          (cv.Pair
            (cv.Pair
              (cv.Num 10)
              (cv.Pair
                (cv.Num 0)
                (cv.Pair
                  (cv.Num 95)
                  (cv.Pair
                    (cv.Num 82)
                    (cv.Pair
                      (cv.Num 101)
                      (cv.Pair
                        (cv.Num 102)
                        (cv.Pair
                          (cv.Num 65)
                          (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))
            (cv.Pair
              (cv.Pair
                (cv.Num 11)
                (cv.Pair
                  (cv.Num 0)
                  (cv.Pair
                    (cv.Num 95)
                    (cv.Pair
                      (cv.Num 82)
                      (cv.Pair
                        (cv.Num 101)
                        (cv.Pair
                          (cv.Num 112)
                          (cv.Pair
                            (cv.Num 108)
                            (cv.Pair
                              (cv.Num 105)
                              (cv.Pair (cv.Num 99) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))))
              (cv.Pair
                (cv.Pair
                  (cv.Num 12)
                  (cv.Pair
                    (cv.Num 0)
                    (cv.Pair
                      (cv.Num 95)
                      (cv.Pair
                        (cv.Num 65)
                        (cv.Pair
                          (cv.Num 110)
                          (cv.Pair
                            (cv.Num 121)
                            (cv.Pair
                              (cv.Num 65)
                              (cv.Pair
                                (cv.Num 114)
                                (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 104) (cv.Num 0))))))))))))
                (cv.Pair
                  (cv.Pair
                    (cv.Num 13)
                    (cv.Pair
                      (cv.Num 0)
                      (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 65) (cv.Pair (cv.Num 100) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
                  (cv.Pair
                    (cv.Pair
                      (cv.Num 14)
                      (cv.Pair
                        (cv.Num 0)
                        (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 83) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 98) (cv.Num 0)))))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Num 15)
                        (cv.Pair
                          (cv.Num 0)
                          (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 108) (cv.Num 0)))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 16)
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 17)
                            (cv.Pair
                              (cv.Num 0)
                              (cv.Pair (cv.Num 95) (cv.Pair (cv.Num 77) (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 100) (cv.Num 0)))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 18)
                              (cv.Pair
                                (cv.Num 0)
                                (cv.Pair
                                  (cv.Num 95)
                                  (cv.Pair
                                    (cv.Num 67)
                                    (cv.Pair
                                      (cv.Num 111)
                                      (cv.Pair
                                        (cv.Num 109)
                                        (cv.Pair
                                          (cv.Num 112)
                                          (cv.Pair
                                            (cv.Num 97)
                                            (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Pair (cv.Num 49) (cv.Num 0))))))))))))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 19)
                                (cv.Pair
                                  (cv.Num 0)
                                  (cv.Pair
                                    (cv.Num 95)
                                    (cv.Pair
                                      (cv.Num 67)
                                      (cv.Pair
                                        (cv.Num 111)
                                        (cv.Pair
                                          (cv.Num 109)
                                          (cv.Pair
                                            (cv.Num 112)
                                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 114) (cv.Pair (cv.Num 101) (cv.Num 0)))))))))))
                              (cv.Pair
                                (cv.Pair
                                  (cv.Num 20)
                                  (cv.Pair
                                    (cv.Num 0)
                                    (cv.Pair
                                      (cv.Num 95)
                                      (cv.Pair
                                        (cv.Num 69)
                                        (cv.Pair
                                          (cv.Num 113)
                                          (cv.Pair
                                            (cv.Num 117)
                                            (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 49) (cv.Num 0))))))))))
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 21)
                                    (cv.Pair
                                      (cv.Num 0)
                                      (cv.Pair
                                        (cv.Num 95)
                                        (cv.Pair
                                          (cv.Num 69)
                                          (cv.Pair
                                            (cv.Num 113)
                                            (cv.Pair (cv.Num 117) (cv.Pair (cv.Num 97) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Num 22)
                                      (cv.Pair
                                        (cv.Num 0)
                                        (cv.Pair
                                          (cv.Num 95)
                                          (cv.Pair
                                            (cv.Num 76)
                                            (cv.Pair
                                              (cv.Num 111)
                                              (cv.Pair
                                                (cv.Num 110)
                                                (cv.Pair
                                                  (cv.Num 103)
                                                  (cv.Pair
                                                    (cv.Num 68)
                                                    (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Pair (cv.Num 49) (cv.Num 0))))))))))))
                                    (cv.Pair
                                      (cv.Pair
                                        (cv.Num 23)
                                        (cv.Pair
                                          (cv.Num 0)
                                          (cv.Pair
                                            (cv.Num 95)
                                            (cv.Pair
                                              (cv.Num 76)
                                              (cv.Pair
                                                (cv.Num 111)
                                                (cv.Pair
                                                  (cv.Num 110)
                                                  (cv.Pair
                                                    (cv.Num 103)
                                                    (cv.Pair (cv.Num 68) (cv.Pair (cv.Num 105) (cv.Pair (cv.Num 118) (cv.Num 0)))))))))))
                                      (cv.Pair
                                        (cv.Pair
                                          (cv.Num 29)
                                          (cv.Pair
                                            (cv.Num 0)
                                            (cv.Pair
                                              (cv.Num 95)
                                              (cv.Pair
                                                (cv.Num 73)
                                                (cv.Pair
                                                  (cv.Num 110)
                                                  (cv.Pair
                                                    (cv.Num 115)
                                                    (cv.Pair
                                                      (cv.Num 116)
                                                      (cv.Pair
                                                        (cv.Num 97)
                                                        (cv.Pair (cv.Num 108) (cv.Pair (cv.Num 108) (cv.Num 0)))))))))))
                                        (cv.Pair
                                          (cv.Pair
                                            (cv.Num 30)
                                            (cv.Pair
                                              (cv.Num 0)
                                              (cv.Pair
                                                (cv.Num 95)
                                                (cv.Pair
                                                  (cv.Num 66)
                                                  (cv.Pair
                                                    (cv.Num 121)
                                                    (cv.Pair
                                                      (cv.Num 116)
                                                      (cv.Pair
                                                        (cv.Num 101)
                                                        (cv.Pair
                                                          (cv.Num 67)
                                                          (cv.Pair
                                                            (cv.Num 111)
                                                            (cv.Pair
                                                              (cv.Num 112)
                                                              (cv.Pair
                                                                (cv.Num 121)
                                                                (cv.Pair
                                                                  (cv.Num 65)
                                                                  (cv.Pair
                                                                    (cv.Num 108)
                                                                    (cv.Pair
                                                                      (cv.Num 105)
                                                                      (cv.Pair (cv.Num 103) (cv.Pair (cv.Num 110) (cv.Num 0)))))))))))))))))
                                          (cv.Pair
                                            (cv.Pair
                                              (cv.Num 31)
                                              (cv.Pair
                                                (cv.Num 0)
                                                (cv.Pair
                                                  (cv.Num 95)
                                                  (cv.Pair
                                                    (cv.Num 73)
                                                    (cv.Pair
                                                      (cv.Num 110)
                                                      (cv.Pair
                                                        (cv.Num 115)
                                                        (cv.Pair
                                                          (cv.Num 116)
                                                          (cv.Pair
                                                            (cv.Num 97)
                                                            (cv.Pair
                                                              (cv.Num 108)
                                                              (cv.Pair
                                                                (cv.Num 108)
                                                                (cv.Pair
                                                                  (cv.Num 68)
                                                                  (cv.Pair
                                                                    (cv.Num 97)
                                                                    (cv.Pair (cv.Num 116) (cv.Pair (cv.Num 97) (cv.Num 0)))))))))))))))
                                            (cv.Pair
                                              (cv.Pair
                                                (cv.Num 33)
                                                (cv.Pair
                                                  (cv.Num 0)
                                                  (cv.Pair
                                                    (cv.Num 95)
                                                    (cv.Pair
                                                      (cv.Num 65)
                                                      (cv.Pair
                                                        (cv.Num 112)
                                                        (cv.Pair
                                                          (cv.Num 112)
                                                          (cv.Pair
                                                            (cv.Num 101)
                                                            (cv.Pair (cv.Num 110) (cv.Pair (cv.Num 100) (cv.Num 0))))))))))
                                              (cv.Pair
                                                (cv.Pair
                                                  (cv.Num 34)
                                                  (cv.Pair
                                                    (cv.Num 0)
                                                    (cv.Pair
                                                      (cv.Num 95)
                                                      (cv.Pair
                                                        (cv.Num 65)
                                                        (cv.Pair
                                                          (cv.Num 112)
                                                          (cv.Pair
                                                            (cv.Num 112)
                                                            (cv.Pair
                                                              (cv.Num 101)
                                                              (cv.Pair
                                                                (cv.Num 110)
                                                                (cv.Pair
                                                                  (cv.Num 100)
                                                                  (cv.Pair
                                                                    (cv.Num 77)
                                                                    (cv.Pair
                                                                      (cv.Num 97)
                                                                      (cv.Pair
                                                                        (cv.Num 105)
                                                                        (cv.Pair
                                                                          (cv.Num 110)
                                                                          (cv.Pair
                                                                            (cv.Num 76)
                                                                            (cv.Pair
                                                                              (cv.Num 111)
                                                                              (cv.Pair
                                                                                (cv.Num 111)
                                                                                (cv.Pair (cv.Num 112) (cv.Num 0))))))))))))))))))
                                                (cv.Pair
                                                  (cv.Pair
                                                    (cv.Num 35)
                                                    (cv.Pair
                                                      (cv.Num 0)
                                                      (cv.Pair
                                                        (cv.Num 95)
                                                        (cv.Pair
                                                          (cv.Num 65)
                                                          (cv.Pair
                                                            (cv.Num 112)
                                                            (cv.Pair
                                                              (cv.Num 112)
                                                              (cv.Pair
                                                                (cv.Num 101)
                                                                (cv.Pair
                                                                  (cv.Num 110)
                                                                  (cv.Pair
                                                                    (cv.Num 100)
                                                                    (cv.Pair
                                                                      (cv.Num 76)
                                                                      (cv.Pair
                                                                        (cv.Num 101)
                                                                        (cv.Pair
                                                                          (cv.Num 110)
                                                                          (cv.Pair
                                                                            (cv.Num 76)
                                                                            (cv.Pair
                                                                              (cv.Num 111)
                                                                              (cv.Pair
                                                                                (cv.Num 111)
                                                                                (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))))))))
                                                  (cv.Pair
                                                    (cv.Pair
                                                      (cv.Num 36)
                                                      (cv.Pair
                                                        (cv.Num 0)
                                                        (cv.Pair
                                                          (cv.Num 95)
                                                          (cv.Pair
                                                            (cv.Num 88)
                                                            (cv.Pair
                                                              (cv.Num 111)
                                                              (cv.Pair
                                                                (cv.Num 114)
                                                                (cv.Pair
                                                                  (cv.Num 76)
                                                                  (cv.Pair
                                                                    (cv.Num 111)
                                                                    (cv.Pair (cv.Num 111) (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))
                                                    (cv.Pair
                                                      (cv.Pair
                                                        (cv.Num 37)
                                                        (cv.Pair
                                                          (cv.Num 0)
                                                          (cv.Pair
                                                            (cv.Num 95)
                                                            (cv.Pair
                                                              (cv.Num 83)
                                                              (cv.Pair
                                                                (cv.Num 109)
                                                                (cv.Pair
                                                                  (cv.Num 97)
                                                                  (cv.Pair
                                                                    (cv.Num 108)
                                                                    (cv.Pair
                                                                      (cv.Num 108)
                                                                      (cv.Pair
                                                                        (cv.Num 110)
                                                                        (cv.Pair
                                                                          (cv.Num 117)
                                                                          (cv.Pair
                                                                            (cv.Num 109)
                                                                            (cv.Pair
                                                                              (cv.Num 68)
                                                                              (cv.Pair
                                                                                (cv.Num 105)
                                                                                (cv.Pair
                                                                                  (cv.Num 118)
                                                                                  (cv.Pair
                                                                                    (cv.Num 77)
                                                                                    (cv.Pair
                                                                                      (cv.Num 111)
                                                                                      (cv.Pair (cv.Num 100) (cv.Num 0))))))))))))))))))
                                                      (cv.Pair
                                                        (cv.Pair
                                                          (cv.Num 38)
                                                          (cv.Pair
                                                            (cv.Num 0)
                                                            (cv.Pair
                                                              (cv.Num 95)
                                                              (cv.Pair
                                                                (cv.Num 83)
                                                                (cv.Pair
                                                                  (cv.Num 116)
                                                                  (cv.Pair
                                                                    (cv.Num 114)
                                                                    (cv.Pair
                                                                      (cv.Num 105)
                                                                      (cv.Pair
                                                                        (cv.Num 110)
                                                                        (cv.Pair
                                                                          (cv.Num 103)
                                                                          (cv.Pair
                                                                            (cv.Num 67)
                                                                            (cv.Pair
                                                                              (cv.Num 109)
                                                                              (cv.Pair
                                                                                (cv.Num 112)
                                                                                (cv.Pair
                                                                                  (cv.Num 76)
                                                                                  (cv.Pair
                                                                                    (cv.Num 111)
                                                                                    (cv.Pair
                                                                                      (cv.Num 111)
                                                                                      (cv.Pair (cv.Num 112) (cv.Num 0)))))))))))))))))
                                                        (cv.Pair
                                                          (cv.Pair
                                                            (cv.Num 39)
                                                            (cv.Pair
                                                              (cv.Num 0)
                                                              (cv.Pair
                                                                (cv.Num 95)
                                                                (cv.Pair
                                                                  (cv.Num 83)
                                                                  (cv.Pair
                                                                    (cv.Num 99)
                                                                    (cv.Pair
                                                                      (cv.Num 97)
                                                                      (cv.Pair
                                                                        (cv.Num 110)
                                                                        (cv.Pair (cv.Num 69) (cv.Pair (cv.Num 113) (cv.Num 0))))))))))
                                                          (cv.Pair
                                                            (cv.Pair
                                                              (cv.Num 40)
                                                              (cv.Pair
                                                                (cv.Num 0)
                                                                (cv.Pair
                                                                  (cv.Num 95)
                                                                  (cv.Pair
                                                                    (cv.Num 83)
                                                                    (cv.Pair
                                                                      (cv.Num 99)
                                                                      (cv.Pair
                                                                        (cv.Num 97)
                                                                        (cv.Pair
                                                                          (cv.Num 110)
                                                                          (cv.Pair
                                                                            (cv.Num 78)
                                                                            (cv.Pair
                                                                              (cv.Num 101)
                                                                              (cv.Pair (cv.Num 113) (cv.Num 0)))))))))))
                                                            (cv.Pair
                                                              (cv.Pair
                                                                (cv.Num 24)
                                                                (cv.Pair
                                                                  (cv.Num 0)
                                                                  (cv.Pair
                                                                    (cv.Num 95)
                                                                    (cv.Pair
                                                                      (cv.Num 77)
                                                                      (cv.Pair
                                                                        (cv.Num 101)
                                                                        (cv.Pair
                                                                          (cv.Num 109)
                                                                          (cv.Pair
                                                                            (cv.Num 67)
                                                                            (cv.Pair
                                                                              (cv.Num 111)
                                                                              (cv.Pair
                                                                                (cv.Num 112)
                                                                                (cv.Pair (cv.Num 121) (cv.Num 0)))))))))))
                                                              (cv.Pair
                                                                (cv.Pair
                                                                  (cv.Num 25)
                                                                  (cv.Pair
                                                                    (cv.Num 0)
                                                                    (cv.Pair
                                                                      (cv.Num 95)
                                                                      (cv.Pair
                                                                        (cv.Num 66)
                                                                        (cv.Pair
                                                                          (cv.Num 121)
                                                                          (cv.Pair
                                                                            (cv.Num 116)
                                                                            (cv.Pair
                                                                              (cv.Num 101)
                                                                              (cv.Pair
                                                                                (cv.Num 67)
                                                                                (cv.Pair
                                                                                  (cv.Num 111)
                                                                                  (cv.Pair
                                                                                    (cv.Num 112)
                                                                                    (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))
                                                                (cv.Pair
                                                                  (cv.Pair
                                                                    (cv.Num 26)
                                                                    (cv.Pair
                                                                      (cv.Num 0)
                                                                      (cv.Pair
                                                                        (cv.Num 95)
                                                                        (cv.Pair
                                                                          (cv.Num 66)
                                                                          (cv.Pair
                                                                            (cv.Num 121)
                                                                            (cv.Pair
                                                                              (cv.Num 116)
                                                                              (cv.Pair
                                                                                (cv.Num 101)
                                                                                (cv.Pair
                                                                                  (cv.Num 67)
                                                                                  (cv.Pair
                                                                                    (cv.Num 111)
                                                                                    (cv.Pair
                                                                                      (cv.Num 112)
                                                                                      (cv.Pair
                                                                                        (cv.Num 121)
                                                                                        (cv.Pair
                                                                                          (cv.Num 65)
                                                                                          (cv.Pair
                                                                                            (cv.Num 100)
                                                                                            (cv.Pair (cv.Num 100) (cv.Num 0)))))))))))))))
                                                                  (cv.Pair
                                                                    (cv.Pair
                                                                      (cv.Num 27)
                                                                      (cv.Pair
                                                                        (cv.Num 0)
                                                                        (cv.Pair
                                                                          (cv.Num 95)
                                                                          (cv.Pair
                                                                            (cv.Num 66)
                                                                            (cv.Pair
                                                                              (cv.Num 121)
                                                                              (cv.Pair
                                                                                (cv.Num 116)
                                                                                (cv.Pair
                                                                                  (cv.Num 101)
                                                                                  (cv.Pair
                                                                                    (cv.Num 67)
                                                                                    (cv.Pair
                                                                                      (cv.Num 111)
                                                                                      (cv.Pair
                                                                                        (cv.Num 112)
                                                                                        (cv.Pair
                                                                                          (cv.Num 121)
                                                                                          (cv.Pair
                                                                                            (cv.Num 83)
                                                                                            (cv.Pair
                                                                                              (cv.Num 117)
                                                                                              (cv.Pair (cv.Num 98) (cv.Num 0)))))))))))))))
                                                                    (cv.Pair
                                                                      (cv.Pair
                                                                        (cv.Num 28)
                                                                        (cv.Pair
                                                                          (cv.Num 0)
                                                                          (cv.Pair
                                                                            (cv.Num 95)
                                                                            (cv.Pair
                                                                              (cv.Num 66)
                                                                              (cv.Pair
                                                                                (cv.Num 121)
                                                                                (cv.Pair
                                                                                  (cv.Num 116)
                                                                                  (cv.Pair
                                                                                    (cv.Num 101)
                                                                                    (cv.Pair
                                                                                      (cv.Num 67)
                                                                                      (cv.Pair
                                                                                        (cv.Num 111)
                                                                                        (cv.Pair
                                                                                          (cv.Num 112)
                                                                                          (cv.Pair
                                                                                            (cv.Num 121)
                                                                                            (cv.Pair
                                                                                              (cv.Num 78)
                                                                                              (cv.Pair
                                                                                                (cv.Num 101)
                                                                                                (cv.Pair (cv.Num 119) (cv.Num 0)))))))))))))))
                                                                      (cv.Pair
                                                                        (cv.Pair
                                                                          (cv.Num 41)
                                                                          (cv.Pair
                                                                            (cv.Num 0)
                                                                            (cv.Pair
                                                                              (cv.Num 95)
                                                                              (cv.Pair
                                                                                (cv.Num 87)
                                                                                (cv.Pair
                                                                                  (cv.Num 111)
                                                                                  (cv.Pair
                                                                                    (cv.Num 114)
                                                                                    (cv.Pair
                                                                                      (cv.Num 100)
                                                                                      (cv.Pair
                                                                                        (cv.Num 67)
                                                                                        (cv.Pair
                                                                                          (cv.Num 111)
                                                                                          (cv.Pair
                                                                                            (cv.Num 112)
                                                                                            (cv.Pair (cv.Num 121) (cv.Num 0))))))))))))
                                                                        (cv.Pair
                                                                          (cv.Pair
                                                                            (cv.Num 42)
                                                                            (cv.Pair
                                                                              (cv.Num 0)
                                                                              (cv.Pair
                                                                                (cv.Num 95)
                                                                                (cv.Pair
                                                                                  (cv.Num 87)
                                                                                  (cv.Pair
                                                                                    (cv.Num 111)
                                                                                    (cv.Pair
                                                                                      (cv.Num 114)
                                                                                      (cv.Pair
                                                                                        (cv.Num 100)
                                                                                        (cv.Pair
                                                                                          (cv.Num 67)
                                                                                          (cv.Pair
                                                                                            (cv.Num 111)
                                                                                            (cv.Pair
                                                                                              (cv.Num 112)
                                                                                              (cv.Pair
                                                                                                (cv.Num 121)
                                                                                                (cv.Pair
                                                                                                  (cv.Num 76)
                                                                                                  (cv.Pair
                                                                                                    (cv.Num 111)
                                                                                                    (cv.Pair
                                                                                                      (cv.Num 111)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 112)
                                                                                                        (cv.Num 0))))))))))))))))
                                                                          (cv.Pair
                                                                            (cv.Pair
                                                                              (cv.Num 43)
                                                                              (cv.Pair
                                                                                (cv.Num 0)
                                                                                (cv.Pair
                                                                                  (cv.Num 95)
                                                                                  (cv.Pair
                                                                                    (cv.Num 87)
                                                                                    (cv.Pair
                                                                                      (cv.Num 111)
                                                                                      (cv.Pair
                                                                                        (cv.Num 114)
                                                                                        (cv.Pair
                                                                                          (cv.Num 100)
                                                                                          (cv.Pair
                                                                                            (cv.Num 67)
                                                                                            (cv.Pair
                                                                                              (cv.Num 111)
                                                                                              (cv.Pair
                                                                                                (cv.Num 112)
                                                                                                (cv.Pair
                                                                                                  (cv.Num 121)
                                                                                                  (cv.Pair
                                                                                                    (cv.Num 65)
                                                                                                    (cv.Pair
                                                                                                      (cv.Num 100)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 100)
                                                                                                        (cv.Num 0)))))))))))))))
                                                                            (cv.Pair
                                                                              (cv.Pair
                                                                                (cv.Num 44)
                                                                                (cv.Pair
                                                                                  (cv.Num 0)
                                                                                  (cv.Pair
                                                                                    (cv.Num 95)
                                                                                    (cv.Pair
                                                                                      (cv.Num 87)
                                                                                      (cv.Pair
                                                                                        (cv.Num 111)
                                                                                        (cv.Pair
                                                                                          (cv.Num 114)
                                                                                          (cv.Pair
                                                                                            (cv.Num 100)
                                                                                            (cv.Pair
                                                                                              (cv.Num 67)
                                                                                              (cv.Pair
                                                                                                (cv.Num 111)
                                                                                                (cv.Pair
                                                                                                  (cv.Num 112)
                                                                                                  (cv.Pair
                                                                                                    (cv.Num 121)
                                                                                                    (cv.Pair
                                                                                                      (cv.Num 83)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 117)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 98)
                                                                                                          (cv.Num 0)))))))))))))))
                                                                              (cv.Pair
                                                                                (cv.Pair
                                                                                  (cv.Num 32)
                                                                                  (cv.Pair
                                                                                    (cv.Num 0)
                                                                                    (cv.Pair
                                                                                      (cv.Num 95)
                                                                                      (cv.Pair
                                                                                        (cv.Num 66)
                                                                                        (cv.Pair
                                                                                          (cv.Num 121)
                                                                                          (cv.Pair
                                                                                            (cv.Num 116)
                                                                                            (cv.Pair
                                                                                              (cv.Num 101)
                                                                                              (cv.Pair
                                                                                                (cv.Num 67)
                                                                                                (cv.Pair
                                                                                                  (cv.Num 111)
                                                                                                  (cv.Pair
                                                                                                    (cv.Num 112)
                                                                                                    (cv.Pair
                                                                                                      (cv.Num 121)
                                                                                                      (cv.Pair
                                                                                                        (cv.Num 76)
                                                                                                        (cv.Pair
                                                                                                          (cv.Num 111)
                                                                                                          (cv.Pair
                                                                                                            (cv.Num 111)
                                                                                                            (cv.Pair
                                                                                                              (cv.Num 112)
                                                                                                              (cv.Num 0))))))))))))))))
                                                                                (cv.Num 0)))))))))))))))))))))))))))))))))))))))
    (cv_genlist_0_lam_____Bignum_locat (cv.Num 23) (cv.Num 0))

/- HOL4: cv_MAP_lam_pair_CASE_lam_lam_pair''' cv_x_v =
cv_if (cv_ispair cv_x_v)
  (cv$Pair
     (cv_if (cv_ispair (cv_fst cv_x_v))
        (cv_if (cv_ispair (cv_snd (cv_fst cv_x_v)))
           (cv$Pair (cv_fst (cv_fst cv_x_v))
              (cv$Pair (cv_fst (cv_snd (cv_fst cv_x_v)))
                 (cv$Pair (cv_snd (cv_snd (cv_fst cv_x_v)))
                    (cv$Pair
                       (let
                          cv0 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv_fst (cv_fst cv_x_v))
                        in
                          cv_if (cv_ispair cv0) (cv_snd cv0) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0)))))) (cv$Num 0))
        (cv$Num 0)) (cv_MAP_lam_pair_CASE_lam_lam_pair''' (cv_snd cv_x_v))) (cv$Num 0) -/
def cv_MAP_lam_pair_CASE_lam_lam_pair''' (cv_x_v : cv) : cv :=
  if h : c2b (cv_ispair cv_x_v) then
    cv.Pair
      (cv_if
        (cv_ispair (cv_fst cv_x_v))
        (cv_if
          (cv_ispair (cv_snd (cv_fst cv_x_v)))
          (cv.Pair
            (cv_fst (cv_fst cv_x_v))
            (cv.Pair
              (cv_fst (cv_snd (cv_fst cv_x_v)))
              (cv.Pair
                (cv_snd (cv_snd (cv_fst cv_x_v)))
                (cv.Pair
                  (let cv1 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv_fst (cv_fst cv_x_v))
                   cv_if (cv_ispair cv1) (cv_snd cv1) (cv.Pair (cv.Num 0) (cv.Num 0)))
                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
          (cv.Num 0))
        (cv.Num 0))
      (cv_MAP_lam_pair_CASE_lam_lam_pair''' (cv_snd cv_x_v))
  else
    cv.Num 0
termination_by sizeOf cv_x_v
decreasing_by all_goals decreasing_with cv_less

/- HOL4: cv_compile_0_x64 cv_data_conf cv_prog =
(let
   cv0 =
     cv_if (cv_ispair cv_data_conf)
       (cv$Pair (cv_fst cv_data_conf)
          (cv$Pair (cv_fst (cv_snd cv_data_conf))
             (cv$Pair (cv_fst (cv_snd (cv_snd cv_data_conf)))
                (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd cv_data_conf))))
                   (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))
                      (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))
                         (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))
                            (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))
                               (cv$Pair (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))))
                                  (cv$Pair (cv$Num 1)
                                     (cv$Pair (cv$Num 0)
                                        (cv$Pair
                                           (cv_fst
                                              (cv_snd
                                                 (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))))))
                                           (cv$Pair
                                              (cv_fst
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))))))))
                                              (cv_snd
                                                 (cv_snd
                                                    (cv_snd
                                                       (cv_snd
                                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))))))))))))))))))))
       (cv$Num 0)
 in
   cv$Pair
     (cv$Pair (cv$Num 7)
        (cv$Pair (cv$Num 4)
           (cv$Pair (cv_data_to_word_FromList_code cv0)
              (cv$Pair
                 (let cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 7) in cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                 (cv$Pair (cv$Num 1) (cv$Num 0))))))
     (cv$Pair
        (cv$Pair (cv$Num 8)
           (cv$Pair (cv$Num 6)
              (cv$Pair (cv_data_to_word_FromList1_code cv0)
                 (cv$Pair
                    (let cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 8) in cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                    (cv$Pair (cv$Num 1) (cv$Num 0))))))
        (cv$Pair
           (cv$Pair (cv$Num 9)
              (cv$Pair (cv$Num 4)
                 (cv$Pair (cv_data_to_word_RefByte_code cv0)
                    (cv$Pair
                       (let
                          cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 9)
                        in
                          cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
           (cv$Pair
              (cv$Pair (cv$Num 10)
                 (cv$Pair (cv$Num 3)
                    (cv$Pair (cv_data_to_word_RefArray_code cv0)
                       (cv$Pair
                          (let
                             cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 10)
                           in
                             cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
              (cv$Pair
                 (cv$Pair (cv$Num 11)
                    (cv$Pair (cv$Num 5)
                       (cv$Pair (cv_data_to_word_Replicate_code cv0)
                          (cv$Pair
                             (let
                                cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 11)
                              in
                                cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                 (cv$Pair
                    (cv$Pair (cv$Num 12)
                       (cv$Pair (cv$Num 4)
                          (cv$Pair (cv_data_to_word_AnyArith_code cv0)
                             (cv$Pair
                                (let
                                   cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 12)
                                 in
                                   cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                    (cv$Pair
                       (cv$Pair (cv$Num 13)
                          (cv$Pair (cv$Num 3)
                             (cv$Pair (cv_data_to_word_Add_code (cv$Num 0))
                                (cv$Pair
                                   (let
                                      cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 13)
                                    in
                                      cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                       (cv$Pair
                          (cv$Pair (cv$Num 14)
                             (cv$Pair (cv$Num 3)
                                (cv$Pair (cv_data_to_word_Sub_code (cv$Num 0))
                                   (cv$Pair
                                      (let
                                         cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 14)
                                       in
                                         cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                          (cv$Pair
                             (cv$Pair (cv$Num 15)
                                (cv$Pair (cv$Num 3)
                                   (cv$Pair (cv_data_to_word_Mul_code (cv$Num 0))
                                      (cv$Pair
                                         (let
                                            cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 15)
                                          in
                                            cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                             (cv$Pair
                                (cv$Pair (cv$Num 16)
                                   (cv$Pair (cv$Num 3)
                                      (cv$Pair (cv_data_to_word_Div_code (cv$Num 0))
                                         (cv$Pair
                                            (let
                                               cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 16)
                                             in
                                               cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                (cv$Pair
                                   (cv$Pair (cv$Num 17)
                                      (cv$Pair (cv$Num 3)
                                         (cv$Pair (cv_data_to_word_Mod_code (cv$Num 0))
                                            (cv$Pair
                                               (let
                                                  cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 17)
                                                in
                                                  cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                   (cv$Pair
                                      (cv$Pair (cv$Num 18)
                                         (cv$Pair (cv$Num 4)
                                            (cv$Pair (cv_data_to_word_Compare1_code cv0)
                                               (cv$Pair
                                                  (let
                                                     cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 18)
                                                   in
                                                     cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                  (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                      (cv$Pair
                                         (cv$Pair (cv$Num 19)
                                            (cv$Pair (cv$Num 3)
                                               (cv$Pair (cv_data_to_word_Compare_code cv0)
                                                  (cv$Pair
                                                     (let
                                                        cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 19)
                                                      in
                                                        cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                     (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                         (cv$Pair
                                            (cv$Pair (cv$Num 20)
                                               (cv$Pair (cv$Num 4)
                                                  (cv$Pair (cv_data_to_word_Equal1_code cv0)
                                                     (cv$Pair
                                                        (let
                                                           cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 20)
                                                         in
                                                           cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                        (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                            (cv$Pair
                                               (cv$Pair (cv$Num 21)
                                                  (cv$Pair (cv$Num 3)
                                                     (cv$Pair (cv_data_to_word_Equal_code cv0)
                                                        (cv$Pair
                                                           (let
                                                              cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 21)
                                                            in
                                                              cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                           (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                               (cv$Pair
                                                  (cv$Pair (cv$Num 22)
                                                     (cv$Pair (cv$Num 7)
                                                        (cv$Pair (cv_data_to_word_LongDiv1_code cv0)
                                                           (cv$Pair
                                                              (let
                                                                 cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 22)
                                                               in
                                                                 cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                              (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                  (cv$Pair
                                                     (cv$Pair (cv$Num 23)
                                                        (cv$Pair (cv$Num 4)
                                                           (cv$Pair (cv_data_to_word_LongDiv_code cv0)
                                                              (cv$Pair
                                                                 (let
                                                                    cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 23)
                                                                  in
                                                                    cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                 (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                     (cv$Pair
                                                        (cv$Pair (cv$Num 29)
                                                           (cv$Pair (cv$Num 3)
                                                              (cv$Pair (cv_data_to_word_Install_code cv0)
                                                                 (cv$Pair
                                                                    (let
                                                                       cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 29)
                                                                     in
                                                                       cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                    (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                        (cv$Pair
                                                           (cv$Pair (cv$Num 30)
                                                              (cv$Pair (cv$Num 5)
                                                                 (cv$Pair (cv_data_to_word_ByteCopyAlign_code cv0)
                                                                    (cv$Pair
                                                                       (let
                                                                          cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 30)
                                                                        in
                                                                          cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                       (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                           (cv$Pair
                                                              (cv$Pair (cv$Num 31)
                                                                 (cv$Pair (cv$Num 4)
                                                                    (cv$Pair (cv_data_to_word_InstallData_code cv0)
                                                                       (cv$Pair
                                                                          (let
                                                                             cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 31)
                                                                           in
                                                                             cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                          (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                              (cv$Pair
                                                                 (cv$Pair (cv$Num 33)
                                                                    (cv$Pair (cv$Num 3)
                                                                       (cv$Pair (cv_data_to_word_Append_code cv0)
                                                                          (cv$Pair
                                                                             (let
                                                                                cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 33)
                                                                              in
                                                                                cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                             (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                 (cv$Pair
                                                                    (cv$Pair (cv$Num 34)
                                                                       (cv$Pair (cv$Num 6)
                                                                          (cv$Pair (cv_data_to_word_AppendMainLoop_code cv0)
                                                                             (cv$Pair
                                                                                (let
                                                                                   cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 34)
                                                                                 in
                                                                                   cv_if (cv_ispair cv1) (cv_snd cv1) (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                    (cv$Pair
                                                                       (cv$Pair (cv$Num 35)
                                                                          (cv$Pair (cv$Num 3)
                                                                             (cv$Pair (cv_data_to_word_AppendLenLoop_code cv0)
                                                                                (cv$Pair
                                                                                   (let
                                                                                      cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 35)
                                                                                    in
                                                                                      cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                        (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                   (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                       (cv$Pair
                                                                          (cv$Pair (cv$Num 36)
                                                                             (cv$Pair (cv$Num 4)
                                                                                (cv$Pair (cv_data_to_word_XorLoop_code cv0)
                                                                                   (cv$Pair
                                                                                      (let
                                                                                         cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 36)
                                                                                       in
                                                                                         cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                           (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                      (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                          (cv$Pair
                                                                             (cv$Pair (cv$Num 37)
                                                                                (cv$Pair (cv$Num 3)
                                                                                   (cv$Pair (cv_data_to_word_SmallnumDivMod_code cv0)
                                                                                      (cv$Pair
                                                                                         (let
                                                                                            cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 37)
                                                                                          in
                                                                                            cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                              (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                         (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                             (cv$Pair
                                                                                (cv$Pair (cv$Num 38)
                                                                                   (cv$Pair (cv$Num 6)
                                                                                      (cv$Pair (cv_data_to_word_StringCmpLoop_code cv0)
                                                                                         (cv$Pair
                                                                                            (let
                                                                                               cv1 = cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 38)
                                                                                             in
                                                                                               cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                 (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                            (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                (cv$Pair
                                                                                   (cv$Pair (cv$Num 39)
                                                                                      (cv$Pair (cv$Num 5)
                                                                                         (cv$Pair (cv_data_to_word_ScanEq_code cv0)
                                                                                            (cv$Pair
                                                                                               (let
                                                                                                  cv1 =
                                                                                                    cv_ALOOKUP (cv_stub_names (cv$Num 0)) (cv$Num 39)
                                                                                                in
                                                                                                  cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                    (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                               (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                   (cv$Pair
                                                                                      (cv$Pair (cv$Num 40)
                                                                                         (cv$Pair (cv$Num 5)
                                                                                            (cv$Pair (cv_data_to_word_ScanNeq_code cv0)
                                                                                               (cv$Pair
                                                                                                  (let
                                                                                                     cv1 =
                                                                                                       cv_ALOOKUP (cv_stub_names (cv$Num 0))
                                                                                                         (cv$Num 40)
                                                                                                   in
                                                                                                     cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                       (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                  (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                      (cv$Pair
                                                                                         (cv$Pair (cv$Num 24)
                                                                                            (cv$Pair (cv$Num 5)
                                                                                               (cv$Pair (cv_data_to_word_MemCopy_code cv0)
                                                                                                  (cv$Pair
                                                                                                     (let
                                                                                                        cv1 =
                                                                                                          cv_ALOOKUP (cv_stub_names (cv$Num 0))
                                                                                                            (cv$Num 24)
                                                                                                      in
                                                                                                        cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                          (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                     (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                         (cv$Pair
                                                                                            (cv$Pair (cv$Num 25)
                                                                                               (cv$Pair (cv$Num 6)
                                                                                                  (cv$Pair (cv_data_to_word_ByteCopy_code cv0)
                                                                                                     (cv$Pair
                                                                                                        (let
                                                                                                           cv1 =
                                                                                                             cv_ALOOKUP (cv_stub_names (cv$Num 0))
                                                                                                               (cv$Num 25)
                                                                                                         in
                                                                                                           cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                             (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                        (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                            (cv$Pair
                                                                                               (cv$Pair (cv$Num 26)
                                                                                                  (cv$Pair (cv$Num 5)
                                                                                                     (cv$Pair
                                                                                                        (cv_data_to_word_ByteCopyAdd_code (cv$Num 0))
                                                                                                        (cv$Pair
                                                                                                           (let
                                                                                                              cv1 =
                                                                                                                cv_ALOOKUP (cv_stub_names (cv$Num 0))
                                                                                                                  (cv$Num 26)
                                                                                                            in
                                                                                                              cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                                (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                           (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                               (cv$Pair
                                                                                                  (cv$Pair (cv$Num 27)
                                                                                                     (cv$Pair (cv$Num 5)
                                                                                                        (cv$Pair
                                                                                                           (cv_data_to_word_ByteCopySub_code
                                                                                                              (cv$Num 0))
                                                                                                           (cv$Pair
                                                                                                              (let
                                                                                                                 cv1 =
                                                                                                                   cv_ALOOKUP
                                                                                                                     (cv_stub_names (cv$Num 0))
                                                                                                                     (cv$Num 27)
                                                                                                               in
                                                                                                                 cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                                   (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                              (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                                  (cv$Pair
                                                                                                     (cv$Pair (cv$Num 28)
                                                                                                        (cv$Pair (cv$Num 4)
                                                                                                           (cv$Pair
                                                                                                              (cv_data_to_word_ByteCopyNew_code cv0)
                                                                                                              (cv$Pair
                                                                                                                 (let
                                                                                                                    cv1 =
                                                                                                                      cv_ALOOKUP
                                                                                                                        (cv_stub_names (cv$Num 0))
                                                                                                                        (cv$Num 28)
                                                                                                                  in
                                                                                                                    cv_if (cv_ispair cv1) (cv_snd cv1)
                                                                                                                      (cv$Pair (cv$Num 0) (cv$Num 0)))
                                                                                                                 (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                                     (cv$Pair
                                                                                                        (cv$Pair (cv$Num 41)
                                                                                                           (cv$Pair (cv$Num 5)
                                                                                                              (cv$Pair
                                                                                                                 (cv_data_to_word_WordCopy_code cv0)
                                                                                                                 (cv$Pair
                                                                                                                    (let
                                                                                                                       cv1 =
                                                                                                                         cv_ALOOKUP
                                                                                                                           (cv_stub_names (cv$Num 0))
                                                                                                                           (cv$Num 41)
                                                                                                                     in
                                                                                                                       cv_if (cv_ispair cv1)
                                                                                                                         (cv_snd cv1)
                                                                                                                         (cv$Pair (cv$Num 0)
                                                                                                                            (cv$Num 0)))
                                                                                                                    (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                                        (cv$Pair
                                                                                                           (cv$Pair (cv$Num 42)
                                                                                                              (cv$Pair (cv$Num 5)
                                                                                                                 (cv$Pair
                                                                                                                    (cv_data_to_word_WordCopyLoop_code
                                                                                                                       cv0)
                                                                                                                    (cv$Pair
                                                                                                                       (let
                                                                                                                          cv1 =
                                                                                                                            cv_ALOOKUP
                                                                                                                              (cv_stub_names
                                                                                                                                 (cv$Num 0))
                                                                                                                              (cv$Num 42)
                                                                                                                        in
                                                                                                                          cv_if (cv_ispair cv1)
                                                                                                                            (cv_snd cv1)
                                                                                                                            (cv$Pair (cv$Num 0)
                                                                                                                               (cv$Num 0)))
                                                                                                                       (cv$Pair (cv$Num 1) (cv$Num 0))))))
                                                                                                           (cv$Pair
                                                                                                              (cv$Pair (cv$Num 43)
                                                                                                                 (cv$Pair (cv$Num 5)
                                                                                                                    (cv$Pair
                                                                                                                       (cv_data_to_word_WordCopyAdd_code
                                                                                                                          cv0)
                                                                                                                       (cv$Pair
                                                                                                                          (let
                                                                                                                             cv1 =
                                                                                                                               cv_ALOOKUP
                                                                                                                                 (cv_stub_names
                                                                                                                                    (cv$Num 0))
                                                                                                                                 (cv$Num 43)
                                                                                                                           in
                                                                                                                             cv_if (cv_ispair cv1)
                                                                                                                               (cv_snd cv1)
                                                                                                                               (cv$Pair (cv$Num 0)
                                                                                                                                  (cv$Num 0)))
                                                                                                                          (cv$Pair (cv$Num 1)
                                                                                                                             (cv$Num 0))))))
                                                                                                              (cv$Pair
                                                                                                                 (cv$Pair (cv$Num 44)
                                                                                                                    (cv$Pair (cv$Num 5)
                                                                                                                       (cv$Pair
                                                                                                                          (cv_data_to_word_WordCopySub_code
                                                                                                                             cv0)
                                                                                                                          (cv$Pair
                                                                                                                             (let
                                                                                                                                cv1 =
                                                                                                                                  cv_ALOOKUP
                                                                                                                                    (cv_stub_names
                                                                                                                                       (cv$Num 0))
                                                                                                                                    (cv$Num 44)
                                                                                                                              in
                                                                                                                                cv_if (cv_ispair cv1)
                                                                                                                                  (cv_snd cv1)
                                                                                                                                  (cv$Pair (cv$Num 0)
                                                                                                                                     (cv$Num 0)))
                                                                                                                             (cv$Pair (cv$Num 1)
                                                                                                                                (cv$Num 0))))))
                                                                                                                 (cv$Pair
                                                                                                                    (cv$Pair (cv$Num 32)
                                                                                                                       (cv$Pair (cv$Num 8)
                                                                                                                          (cv$Pair
                                                                                                                             (cv_data_to_word_ByteCopyLoop_code
                                                                                                                                cv0)
                                                                                                                             (cv$Pair
                                                                                                                                (let
                                                                                                                                   cv1 =
                                                                                                                                     cv_ALOOKUP
                                                                                                                                       (cv_stub_names
                                                                                                                                          (cv$Num 0))
                                                                                                                                       (cv$Num 32)
                                                                                                                                 in
                                                                                                                                   cv_if
                                                                                                                                     (cv_ispair cv1)
                                                                                                                                     (cv_snd cv1)
                                                                                                                                     (cv$Pair
                                                                                                                                        (cv$Num 0)
                                                                                                                                        (cv$Num 0)))
                                                                                                                                (cv$Pair (cv$Num 1)
                                                                                                                                   (cv$Num 0))))))
                                                                                                                    (cv_APPEND
                                                                                                                       (cv_MAP_lam_pair_CASE_lam_lam_pair'''
                                                                                                                          (cv_word_bignum_generated_bignum_stubs
                                                                                                                             (cv_asm_arch_width_bits
                                                                                                                                (cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                                                                   cv0)) (cv$Num 45)))
                                                                                                                       (cv_backend_cv_map_compile_part
                                                                                                                          cv0 cv_prog)))))))))))))))))))))))))))))))))))))))) -/
def cv_compile_0_x64 (cv_data_conf cv_prog : cv) : cv :=
  let cv2 := cv_if
      (cv_ispair cv_data_conf)
      (cv.Pair
        (cv_fst cv_data_conf)
        (cv.Pair
          (cv_fst (cv_snd cv_data_conf))
          (cv.Pair
            (cv_fst (cv_snd (cv_snd cv_data_conf)))
            (cv.Pair
              (cv_fst (cv_snd (cv_snd (cv_snd cv_data_conf))))
              (cv.Pair
                (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))
                (cv.Pair
                  (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))
                  (cv.Pair
                    (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))
                    (cv.Pair
                      (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))
                      (cv.Pair
                        (cv_fst (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))))
                        (cv.Pair
                          (cv.Num 1)
                          (cv.Pair
                            (cv.Num 0)
                            (cv.Pair
                              (cv_fst
                                (cv_snd
                                  (cv_snd
                                    (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))))))
                              (cv.Pair
                                (cv_fst
                                  (cv_snd
                                    (cv_snd
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf)))))))))))))
                                (cv_snd
                                  (cv_snd
                                    (cv_snd
                                      (cv_snd
                                        (cv_snd
                                          (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd (cv_snd cv_data_conf))))))))))))))))))))))))))
      (cv.Num 0)
  cv.Pair
    (cv.Pair
      (cv.Num 7)
      (cv.Pair
        (cv.Num 4)
        (cv.Pair
          (backend_word_cv.cv_data_to_word_FromList_code cv2)
          (cv.Pair
            (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 7)
             cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
            (cv.Pair (cv.Num 1) (cv.Num 0))))))
    (cv.Pair
      (cv.Pair
        (cv.Num 8)
        (cv.Pair
          (cv.Num 6)
          (cv.Pair
            (backend_word_cv.cv_data_to_word_FromList1_code cv2)
            (cv.Pair
              (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 8)
               cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
              (cv.Pair (cv.Num 1) (cv.Num 0))))))
      (cv.Pair
        (cv.Pair
          (cv.Num 9)
          (cv.Pair
            (cv.Num 4)
            (cv.Pair
              (backend_word_cv.cv_data_to_word_RefByte_code cv2)
              (cv.Pair
                (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 9)
                 cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                (cv.Pair (cv.Num 1) (cv.Num 0))))))
        (cv.Pair
          (cv.Pair
            (cv.Num 10)
            (cv.Pair
              (cv.Num 3)
              (cv.Pair
                (backend_word_cv.cv_data_to_word_RefArray_code cv2)
                (cv.Pair
                  (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 10)
                   cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
          (cv.Pair
            (cv.Pair
              (cv.Num 11)
              (cv.Pair
                (cv.Num 5)
                (cv.Pair
                  (backend_word_cv.cv_data_to_word_Replicate_code cv2)
                  (cv.Pair
                    (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 11)
                     cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
            (cv.Pair
              (cv.Pair
                (cv.Num 12)
                (cv.Pair
                  (cv.Num 4)
                  (cv.Pair
                    (backend_word_cv.cv_data_to_word_AnyArith_code cv2)
                    (cv.Pair
                      (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 12)
                       cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                      (cv.Pair (cv.Num 1) (cv.Num 0))))))
              (cv.Pair
                (cv.Pair
                  (cv.Num 13)
                  (cv.Pair
                    (cv.Num 3)
                    (cv.Pair
                      (backend_word_cv.cv_data_to_word_Add_code (cv.Num 0))
                      (cv.Pair
                        (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 13)
                         cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                        (cv.Pair (cv.Num 1) (cv.Num 0))))))
                (cv.Pair
                  (cv.Pair
                    (cv.Num 14)
                    (cv.Pair
                      (cv.Num 3)
                      (cv.Pair
                        (backend_word_cv.cv_data_to_word_Sub_code (cv.Num 0))
                        (cv.Pair
                          (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 14)
                           cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                          (cv.Pair (cv.Num 1) (cv.Num 0))))))
                  (cv.Pair
                    (cv.Pair
                      (cv.Num 15)
                      (cv.Pair
                        (cv.Num 3)
                        (cv.Pair
                          (backend_word_cv.cv_data_to_word_Mul_code (cv.Num 0))
                          (cv.Pair
                            (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 15)
                             cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                            (cv.Pair (cv.Num 1) (cv.Num 0))))))
                    (cv.Pair
                      (cv.Pair
                        (cv.Num 16)
                        (cv.Pair
                          (cv.Num 3)
                          (cv.Pair
                            (backend_word_cv.cv_data_to_word_Div_code (cv.Num 0))
                            (cv.Pair
                              (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 16)
                               cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                              (cv.Pair (cv.Num 1) (cv.Num 0))))))
                      (cv.Pair
                        (cv.Pair
                          (cv.Num 17)
                          (cv.Pair
                            (cv.Num 3)
                            (cv.Pair
                              (backend_word_cv.cv_data_to_word_Mod_code (cv.Num 0))
                              (cv.Pair
                                (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 17)
                                 cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                (cv.Pair (cv.Num 1) (cv.Num 0))))))
                        (cv.Pair
                          (cv.Pair
                            (cv.Num 18)
                            (cv.Pair
                              (cv.Num 4)
                              (cv.Pair
                                (backend_word_cv.cv_data_to_word_Compare1_code cv2)
                                (cv.Pair
                                  (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 18)
                                   cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
                          (cv.Pair
                            (cv.Pair
                              (cv.Num 19)
                              (cv.Pair
                                (cv.Num 3)
                                (cv.Pair
                                  (backend_word_cv.cv_data_to_word_Compare_code cv2)
                                  (cv.Pair
                                    (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 19)
                                     cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
                            (cv.Pair
                              (cv.Pair
                                (cv.Num 20)
                                (cv.Pair
                                  (cv.Num 4)
                                  (cv.Pair
                                    (backend_word_cv.cv_data_to_word_Equal1_code cv2)
                                    (cv.Pair
                                      (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 20)
                                       cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                      (cv.Pair (cv.Num 1) (cv.Num 0))))))
                              (cv.Pair
                                (cv.Pair
                                  (cv.Num 21)
                                  (cv.Pair
                                    (cv.Num 3)
                                    (cv.Pair
                                      (backend_word_cv.cv_data_to_word_Equal_code cv2)
                                      (cv.Pair
                                        (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 21)
                                         cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                        (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                (cv.Pair
                                  (cv.Pair
                                    (cv.Num 22)
                                    (cv.Pair
                                      (cv.Num 7)
                                      (cv.Pair
                                        (backend_word_cv.cv_data_to_word_LongDiv1_code cv2)
                                        (cv.Pair
                                          (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 22)
                                           cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                          (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                  (cv.Pair
                                    (cv.Pair
                                      (cv.Num 23)
                                      (cv.Pair
                                        (cv.Num 4)
                                        (cv.Pair
                                          (backend_word_cv.cv_data_to_word_LongDiv_code cv2)
                                          (cv.Pair
                                            (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 23)
                                             cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                            (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                    (cv.Pair
                                      (cv.Pair
                                        (cv.Num 29)
                                        (cv.Pair
                                          (cv.Num 3)
                                          (cv.Pair
                                            (backend_word_cv.cv_data_to_word_Install_code cv2)
                                            (cv.Pair
                                              (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 29)
                                               cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                              (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                      (cv.Pair
                                        (cv.Pair
                                          (cv.Num 30)
                                          (cv.Pair
                                            (cv.Num 5)
                                            (cv.Pair
                                              (backend_word_cv.cv_data_to_word_ByteCopyAlign_code cv2)
                                              (cv.Pair
                                                (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 30)
                                                 cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                        (cv.Pair
                                          (cv.Pair
                                            (cv.Num 31)
                                            (cv.Pair
                                              (cv.Num 4)
                                              (cv.Pair
                                                (backend_word_cv.cv_data_to_word_InstallData_code cv2)
                                                (cv.Pair
                                                  (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 31)
                                                   cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                          (cv.Pair
                                            (cv.Pair
                                              (cv.Num 33)
                                              (cv.Pair
                                                (cv.Num 3)
                                                (cv.Pair
                                                  (backend_word_cv.cv_data_to_word_Append_code cv2)
                                                  (cv.Pair
                                                    (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 33)
                                                     cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                            (cv.Pair
                                              (cv.Pair
                                                (cv.Num 34)
                                                (cv.Pair
                                                  (cv.Num 6)
                                                  (cv.Pair
                                                    (backend_word_cv.cv_data_to_word_AppendMainLoop_code cv2)
                                                    (cv.Pair
                                                      (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 34)
                                                       cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                      (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                              (cv.Pair
                                                (cv.Pair
                                                  (cv.Num 35)
                                                  (cv.Pair
                                                    (cv.Num 3)
                                                    (cv.Pair
                                                      (backend_word_cv.cv_data_to_word_AppendLenLoop_code cv2)
                                                      (cv.Pair
                                                        (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 35)
                                                         cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                        (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                (cv.Pair
                                                  (cv.Pair
                                                    (cv.Num 36)
                                                    (cv.Pair
                                                      (cv.Num 4)
                                                      (cv.Pair
                                                        (backend_word_cv.cv_data_to_word_XorLoop_code cv2)
                                                        (cv.Pair
                                                          (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 36)
                                                           cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                          (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                  (cv.Pair
                                                    (cv.Pair
                                                      (cv.Num 37)
                                                      (cv.Pair
                                                        (cv.Num 3)
                                                        (cv.Pair
                                                          (backend_word_cv.cv_data_to_word_SmallnumDivMod_code cv2)
                                                          (cv.Pair
                                                            (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 37)
                                                             cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                            (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                    (cv.Pair
                                                      (cv.Pair
                                                        (cv.Num 38)
                                                        (cv.Pair
                                                          (cv.Num 6)
                                                          (cv.Pair
                                                            (backend_word_cv.cv_data_to_word_StringCmpLoop_code cv2)
                                                            (cv.Pair
                                                              (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 38)
                                                               cv_if (cv_ispair cv3) (cv_snd cv3) (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                              (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                      (cv.Pair
                                                        (cv.Pair
                                                          (cv.Num 39)
                                                          (cv.Pair
                                                            (cv.Num 5)
                                                            (cv.Pair
                                                              (backend_word_cv.cv_data_to_word_ScanEq_code cv2)
                                                              (cv.Pair
                                                                (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 39)
                                                                 cv_if
                                                                   (cv_ispair cv3)
                                                                   (cv_snd cv3)
                                                                   (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                        (cv.Pair
                                                          (cv.Pair
                                                            (cv.Num 40)
                                                            (cv.Pair
                                                              (cv.Num 5)
                                                              (cv.Pair
                                                                (backend_word_cv.cv_data_to_word_ScanNeq_code cv2)
                                                                (cv.Pair
                                                                  (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 40)
                                                                   cv_if
                                                                     (cv_ispair cv3)
                                                                     (cv_snd cv3)
                                                                     (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                          (cv.Pair
                                                            (cv.Pair
                                                              (cv.Num 24)
                                                              (cv.Pair
                                                                (cv.Num 5)
                                                                (cv.Pair
                                                                  (backend_word_cv.cv_data_to_word_MemCopy_code cv2)
                                                                  (cv.Pair
                                                                    (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 24)
                                                                     cv_if
                                                                       (cv_ispair cv3)
                                                                       (cv_snd cv3)
                                                                       (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                            (cv.Pair
                                                              (cv.Pair
                                                                (cv.Num 25)
                                                                (cv.Pair
                                                                  (cv.Num 6)
                                                                  (cv.Pair
                                                                    (backend_word_cv.cv_data_to_word_ByteCopy_code cv2)
                                                                    (cv.Pair
                                                                      (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 25)
                                                                       cv_if
                                                                         (cv_ispair cv3)
                                                                         (cv_snd cv3)
                                                                         (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                      (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                              (cv.Pair
                                                                (cv.Pair
                                                                  (cv.Num 26)
                                                                  (cv.Pair
                                                                    (cv.Num 5)
                                                                    (cv.Pair
                                                                      (backend_word_cv.cv_data_to_word_ByteCopyAdd_code
                                                                        (cv.Num 0))
                                                                      (cv.Pair
                                                                        (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 26)
                                                                         cv_if
                                                                           (cv_ispair cv3)
                                                                           (cv_snd cv3)
                                                                           (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                        (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                (cv.Pair
                                                                  (cv.Pair
                                                                    (cv.Num 27)
                                                                    (cv.Pair
                                                                      (cv.Num 5)
                                                                      (cv.Pair
                                                                        (backend_word_cv.cv_data_to_word_ByteCopySub_code
                                                                          (cv.Num 0))
                                                                        (cv.Pair
                                                                          (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 27)
                                                                           cv_if
                                                                             (cv_ispair cv3)
                                                                             (cv_snd cv3)
                                                                             (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                          (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                  (cv.Pair
                                                                    (cv.Pair
                                                                      (cv.Num 28)
                                                                      (cv.Pair
                                                                        (cv.Num 4)
                                                                        (cv.Pair
                                                                          (backend_word_cv.cv_data_to_word_ByteCopyNew_code cv2)
                                                                          (cv.Pair
                                                                            (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 28)
                                                                             cv_if
                                                                               (cv_ispair cv3)
                                                                               (cv_snd cv3)
                                                                               (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                            (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                    (cv.Pair
                                                                      (cv.Pair
                                                                        (cv.Num 41)
                                                                        (cv.Pair
                                                                          (cv.Num 5)
                                                                          (cv.Pair
                                                                            (backend_word_cv.cv_data_to_word_WordCopy_code cv2)
                                                                            (cv.Pair
                                                                              (let cv3 := cv_ALOOKUP (cv_stub_names (cv.Num 0)) (cv.Num 41)
                                                                               cv_if
                                                                                 (cv_ispair cv3)
                                                                                 (cv_snd cv3)
                                                                                 (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                              (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                      (cv.Pair
                                                                        (cv.Pair
                                                                          (cv.Num 42)
                                                                          (cv.Pair
                                                                            (cv.Num 5)
                                                                            (cv.Pair
                                                                              (backend_word_cv.cv_data_to_word_WordCopyLoop_code
                                                                                cv2)
                                                                              (cv.Pair
                                                                                (let cv3 := cv_ALOOKUP
                                                                                    (cv_stub_names (cv.Num 0))
                                                                                    (cv.Num 42)
                                                                                 cv_if
                                                                                   (cv_ispair cv3)
                                                                                   (cv_snd cv3)
                                                                                   (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                                (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                        (cv.Pair
                                                                          (cv.Pair
                                                                            (cv.Num 43)
                                                                            (cv.Pair
                                                                              (cv.Num 5)
                                                                              (cv.Pair
                                                                                (backend_word_cv.cv_data_to_word_WordCopyAdd_code
                                                                                  cv2)
                                                                                (cv.Pair
                                                                                  (let cv3 := cv_ALOOKUP
                                                                                      (cv_stub_names (cv.Num 0))
                                                                                      (cv.Num 43)
                                                                                   cv_if
                                                                                     (cv_ispair cv3)
                                                                                     (cv_snd cv3)
                                                                                     (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                                  (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                          (cv.Pair
                                                                            (cv.Pair
                                                                              (cv.Num 44)
                                                                              (cv.Pair
                                                                                (cv.Num 5)
                                                                                (cv.Pair
                                                                                  (backend_word_cv.cv_data_to_word_WordCopySub_code
                                                                                    cv2)
                                                                                  (cv.Pair
                                                                                    (let cv3 := cv_ALOOKUP
                                                                                        (cv_stub_names (cv.Num 0))
                                                                                        (cv.Num 44)
                                                                                     cv_if
                                                                                       (cv_ispair cv3)
                                                                                       (cv_snd cv3)
                                                                                       (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                                    (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                            (cv.Pair
                                                                              (cv.Pair
                                                                                (cv.Num 32)
                                                                                (cv.Pair
                                                                                  (cv.Num 8)
                                                                                  (cv.Pair
                                                                                    (backend_word_cv.cv_data_to_word_ByteCopyLoop_code
                                                                                      cv2)
                                                                                    (cv.Pair
                                                                                      (let cv3 := cv_ALOOKUP
                                                                                          (cv_stub_names (cv.Num 0))
                                                                                          (cv.Num 32)
                                                                                       cv_if
                                                                                         (cv_ispair cv3)
                                                                                         (cv_snd cv3)
                                                                                         (cv.Pair (cv.Num 0) (cv.Num 0)))
                                                                                      (cv.Pair (cv.Num 1) (cv.Num 0))))))
                                                                              (cv_APPEND
                                                                                (cv_MAP_lam_pair_CASE_lam_lam_pair'''
                                                                                  (backend_word_cv.cv_word_bignum_generated_bignum_stubs
                                                                                    (backend_cv.cv_asm_arch_width_bits
                                                                                      (backend_cv.cv_data_to_word_recordtype.config.seldef.arch_width
                                                                                        cv2))
                                                                                    (cv.Num 45)))
                                                                                (backend_word_cv.cv_backend_cv_map_compile_part
                                                                                  cv2
                                                                                  cv_prog)))))))))))))))))))))))))))))))))))))))

/- HOL4: cv_to_word_0_x64 cv_c cv_p =
(let
   cv0 = cv_backend_to_data cv_c cv_p
 in
   cv_if (cv_ispair cv0)
     (let cv1 = cv_compile_0_x64 (cv_backend_recordtype.config.seldef.data_conf (cv_fst cv0)) (cv_snd cv0) in cv$Pair (cv_fst cv0) cv1) (cv$Num 0)) -/
def cv_to_word_0_x64 (cv_c cv_p : cv) : cv :=
  let cv2 := to_data_cv.cv_backend_to_data cv_c cv_p
  cv_if
    (cv_ispair cv2)
    (let cv3 := cv_compile_0_x64 (backend_cv.cv_backend_recordtype.config.seldef.data_conf (cv_fst cv2)) (cv_snd cv2)
     cv.Pair (cv_fst cv2) cv3)
    (cv.Num 0)

/- HOL4: cv_compile_cake_x64 cv_c cv_p = cv_if (cv_ml_prog_prog_syntax_ok cv_p) (cv_from_word_0_x64 (cv_to_word_0_x64 cv_c cv_p)) (cv$Num 0) -/
def cv_compile_cake_x64 (cv_c cv_p : cv) : cv :=
  cv_if (backend_cv.cv_ml_prog_prog_syntax_ok cv_p) (cv_from_word_0_x64 (cv_to_word_0_x64 cv_c cv_p)) (cv.Num 0)

end backend_x64_cv
