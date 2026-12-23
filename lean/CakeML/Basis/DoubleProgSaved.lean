import CakeML.Basis.DoubleProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.DoubleCerts

noncomputable section
open Classical

namespace DoubleProg
open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: FLOAT64 twicemaxulp twicemaxulp_v -/
theorem twicemaxulp_v_thm :
    FLOAT64 twicemaxulp twicemaxulp_v := by mc_saved

/- HOL4: (FLOAT64 --> WORD) significand significand_v -/
theorem significand_v_thm :
    Arrow FLOAT64 (@WORD (Fin 64)) significand significand_v := by mc_saved

/- HOL4: (FLOAT64 --> WORD) sign sign_v -/
theorem sign_v_thm :
    Arrow FLOAT64 (@WORD (Fin 64)) sign sign_v := by mc_saved

/- HOL4: (STRING_TYPE --> STRING_TYPE) prepareString preparestring_v -/
theorem preparestring_v_thm :
    Arrow STRING_TYPE STRING_TYPE prepareString preparestring_v := by mc_saved

/- HOL4: FLOAT64 poszero64 poszero64_v -/
theorem poszero64_v_thm :
    FLOAT64 poszero64 poszero64_v := by mc_saved

/- HOL4: FLOAT64 posmin64 posmin64_v -/
theorem posmin64_v_thm :
    FLOAT64 posmin64 posmin64_v := by mc_saved

/- HOL4: FLOAT64 posinf64 posinf64_v -/
theorem posinf64_v_thm :
    FLOAT64 posinf64 posinf64_v := by mc_saved

/- HOL4: FLOAT64 neginf64 neginf64_v -/
theorem neginf64_v_thm :
    FLOAT64 neginf64 neginf64_v := by mc_saved

/- HOL4: FLOAT64 maxulp maxulp_v -/
theorem maxulp_v_thm :
    FLOAT64 maxulp maxulp_v := by mc_saved

/- HOL4: (WORD8 --> BOOL) is_0_byte is_0_byte_v -/
theorem is_0_byte_v_thm :
    Arrow (@WORD (Fin 8)) BOOL is_0_byte is_0_byte_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) fnext_lo fnext_lo_v -/
theorem fnext_lo_v_thm :
    Arrow FLOAT64 FLOAT64 fnext_lo fnext_lo_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) fnext_hi fnext_hi_v -/
theorem fnext_hi_v_thm :
    Arrow FLOAT64 FLOAT64 fnext_hi fnext_hi_v := by mc_saved

/- HOL4: FLOAT64 flt_max flt_max_v -/
theorem flt_max_v_thm :
    FLOAT64 flt_max flt_max_v := by mc_saved

/- HOL4: (FLOAT64 --> BOOL) float_is_zero float_is_zero_v -/
theorem float_is_zero_v_thm :
    Arrow FLOAT64 BOOL float_is_zero float_is_zero_v := by mc_saved

/- HOL4: (FLOAT64 --> BOOL) float_is_finite float_is_finite_v -/
theorem float_is_finite_v_thm :
    Arrow FLOAT64 BOOL float_is_finite float_is_finite_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) ffloat_ulp ffloat_ulp_v -/
theorem ffloat_ulp_v_thm :
    Arrow FLOAT64 FLOAT64 ffloat_ulp ffloat_ulp_v := by mc_saved

/- HOL4: (FLOAT64 --> WORD) exponent exponent_v -/
theorem exponent_v_thm :
    Arrow FLOAT64 (@WORD (Fin 64)) exponent exponent_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) float64_neg double_uminus_v -/
theorem double_uminus_v_thm :
    Arrow FLOAT64 FLOAT64 float64_neg double_uminus_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> FLOAT64) float64_mul double_times_v -/
theorem double_times_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_mul double_times_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) float64_sqrt double_sqrt_v -/
theorem double_sqrt_v_thm :
    Arrow FLOAT64 FLOAT64 float64_sqrt double_sqrt_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> FLOAT64) float64_add double_plus_v -/
theorem double_plus_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_add double_plus_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> FLOAT64) float64_sub double_minus_v -/
theorem double_minus_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_sub double_minus_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> BOOL) float64_less double_lt_v -/
theorem double_lt_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_less double_lt_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> BOOL) float64_less_equal double_le_v -/
theorem double_le_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_less_equal double_le_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> BOOL) float64_greater double_gt_v -/
theorem double_gt_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_greater double_gt_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> BOOL) float64_greater_equal double_ge_v -/
theorem double_ge_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_greater_equal double_ge_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> BOOL) float64_equal double_eq_v -/
theorem double_eq_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 BOOL) float64_equal double_eq_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64 --> FLOAT64) float64_div double_div_v -/
theorem double_div_v_thm :
    Arrow FLOAT64 (Arrow FLOAT64 FLOAT64) float64_div double_div_v := by mc_saved

/- HOL4: (FLOAT64 --> FLOAT64) float64_abs double_abs_v -/
theorem double_abs_v_thm :
    Arrow FLOAT64 FLOAT64 float64_abs double_abs_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD --> FLOAT64) construct construct_v -/
theorem construct_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) FLOAT64))
      construct construct_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_7 byte_7_v -/
theorem byte_7_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_7 byte_7_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_6 byte_6_v -/
theorem byte_6_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_6 byte_6_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_5 byte_5_v -/
theorem byte_5_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_5 byte_5_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_4 byte_4_v -/
theorem byte_4_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_4 byte_4_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_3 byte_3_v -/
theorem byte_3_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_3 byte_3_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_2 byte_2_v -/
theorem byte_2_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_2 byte_2_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_1 byte_1_v -/
theorem byte_1_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_1 byte_1_v := by mc_saved

/- HOL4: (WORD --> WORD8) byte_0 byte_0_v -/
theorem byte_0_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 8)) byte_0 byte_0_v := by mc_saved

end DoubleProg
