import CakeML.Basis.RatProg
import CakeML.Aux.MCUPartB.RatCerts

open Classical
noncomputable section

namespace RatProg

open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude PrettyPrinterProg mlrat

/- HOL4: ⊢ (RATIONAL_TYPE --> STRING_TYPE) toString tostring_v -/
theorem tostring_v_thm :
    Arrow RATIONAL_TYPE STRING_TYPE mlrat.toString tostring_v := by
  exact _root_.Aux.M6PartB.rationalArrow

/- HOL4: ⊢ (INT --> RATIONAL_TYPE) rational_of_int rational_of_int_v -/
theorem rational_of_int_v_thm :
    Arrow INT RATIONAL_TYPE rational_of_int rational_of_int_v := by
  exact _root_.Aux.MCUPartB.c_rational_of_int

/- HOL4: ⊢ (RAT_TYPE --> RAT_TYPE --> RAT_TYPE) rat_min rat_min_v -/
theorem rat_min_v_thm :
    Arrow RAT_TYPE (Arrow RAT_TYPE RAT_TYPE) rat_min rat_min_v := by
  exact _root_.Aux.MCUPartB.c_rat_min

/- HOL4: ⊢ (RAT_TYPE --> RAT_TYPE --> RAT_TYPE) rat_max rat_max_v -/
theorem rat_max_v_thm :
    Arrow RAT_TYPE (Arrow RAT_TYPE RAT_TYPE) rat_max rat_max_v := by
  exact _root_.Aux.MCUPartB.c_rat_max

/- HOL4: [EqualityType RAT_TYPE]
⊢ (RAT_TYPE --> INT) RAT_INT_CEILING rat_int_ceiling_v -/
theorem rat_int_ceiling_v_thm :
    EqualityType RAT_TYPE →
    Arrow RAT_TYPE INT RAT_INT_CEILING rat_int_ceiling_v := by
  exact _root_.Aux.MCUPartB.c_rat_ceiling

/- HOL4: ⊢ (RAT_TYPE --> RAT_TYPE --> BOOL) $> rat_gre_v -/
theorem rat_gre_v_thm :
    Arrow RAT_TYPE (Arrow RAT_TYPE BOOL) GT.gt rat_gre_v := by
  exact _root_.Aux.MCUPartB.c_rat_gre

/- HOL4: ⊢ (RAT_TYPE --> RAT_TYPE --> BOOL) $>= rat_geq_v -/
theorem rat_geq_v_thm :
    Arrow RAT_TYPE (Arrow RAT_TYPE BOOL) GE.ge rat_geq_v := by
  exact _root_.Aux.MCUPartB.c_rat_geq

/- HOL4: ⊢ PRECONDITION (v2 ≠ 0) ⇒ (Eq RAT_TYPE v1 --> Eq RAT_TYPE v2 --> RAT_TYPE) $/ rat_div_v -/
theorem rat_div_v_thm (v1 v2 : rat) :
    PRECONDITION (v2 ≠ 0) →
    Arrow (ml_translator.Eq RAT_TYPE v1) (Arrow (ml_translator.Eq RAT_TYPE v2) RAT_TYPE)
      rat_div rat_div_v := by
  exact fun h => _root_.Aux.MCUPartB.eqArr2 (_root_.Aux.MCUPartB.ap_rat_div v1 v2 h)

/- HOL4: ⊢ (RAT_TYPE --> RAT_TYPE) numeric_negate rat_ainv_v -/
theorem rat_ainv_v_thm :
    Arrow RAT_TYPE RAT_TYPE Neg.neg rat_ainv_v := by
  exact _root_.Aux.MCUPartB.c_rat_ainv

/- HOL4: ⊢ (RATIONAL_TYPE --> PP_DATA_TYPE) pp_rat pp_rat_v -/
theorem pp_rat_v_thm :
    Arrow RATIONAL_TYPE PP_DATA_TYPE pp_rat pp_rat_v := by
  exact _root_.Aux.MCUPartB.c_pp_rat

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> RATIONAL_TYPE) pair_sub pair_sub_v -/
theorem pair_sub_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_sub pair_sub_v := by
  exact _root_.Aux.MCUPartB.c_pair_sub

/- HOL4: ⊢ (RATIONAL_TYPE --> INT) pair_num pair_num_v -/
theorem pair_num_v_thm :
    Arrow RATIONAL_TYPE INT pair_num pair_num_v := by
  exact _root_.Aux.MCUPartB.c_pair_num

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> RATIONAL_TYPE) pair_mul pair_mul_v -/
theorem pair_mul_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_mul pair_mul_v := by
  exact _root_.Aux.MCUPartB.c_pair_mul

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> BOOL) pair_lt pair_lt_v -/
theorem pair_lt_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE BOOL) pair_lt pair_lt_v := by
  exact _root_.Aux.MCUPartB.c_pair_lt

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> BOOL) pair_le pair_le_v -/
theorem pair_le_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE BOOL) pair_le pair_le_v := by
  exact _root_.Aux.MCUPartB.c_pair_le

/- HOL4: ⊢ (RATIONAL_TYPE --> BOOL) pair_is_int pair_is_int_v -/
theorem pair_is_int_v_thm :
    Arrow RATIONAL_TYPE BOOL pair_is_int pair_is_int_v := by
  exact _root_.Aux.MCUPartB.c_pair_is_int

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE) pair_inv pair_inv_v -/
theorem pair_inv_v_thm :
    Arrow RATIONAL_TYPE RATIONAL_TYPE pair_inv pair_inv_v := by
  exact _root_.Aux.MCUPartB.c_pair_inv

/- HOL4: [PRECONDITION (pair_floor_side v3)]
⊢ (Eq RATIONAL_TYPE v3 --> INT) pair_floor pair_floor_v -/
theorem pair_floor_v_thm (v3 : rational) :
    PRECONDITION (pair_floor_side v3) →
    Arrow (ml_translator.Eq RATIONAL_TYPE v3) INT pair_floor pair_floor_v := by
  exact fun h => _root_.Aux.MCUPartB.eqArr1 (_root_.Aux.MCUPartB.ap_pair_floor v3 h)

/- HOL4: ⊢ (RATIONAL_TYPE --> NUM) pair_denom pair_denom_v -/
theorem pair_denom_v_thm :
    Arrow RATIONAL_TYPE NUM pair_denom pair_denom_v := by
  exact _root_.Aux.MCUPartB.c_pair_denom

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> ORDERING_TYPE) pair_compare pair_compare_v -/
theorem pair_compare_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE ORDERING_TYPE) pair_compare pair_compare_v := by
  exact _root_.Aux.MCUPartB.c_pair_compare

/- HOL4: ⊢ (RATIONAL_TYPE --> RATIONAL_TYPE --> RATIONAL_TYPE) pair_add pair_add_v -/
theorem pair_add_v_thm :
    Arrow RATIONAL_TYPE (Arrow RATIONAL_TYPE RATIONAL_TYPE) pair_add pair_add_v := by
  exact _root_.Aux.MCUPartB.c_pair_add

/- HOL4: ⊢ (INT --> NUM --> RATIONAL_TYPE) div_gcd div_gcd_v -/
theorem div_gcd_v_thm :
    Arrow INT (Arrow NUM RATIONAL_TYPE) div_gcd div_gcd_v := by
  exact _root_.Aux.MCUPartB.c_div_gcd

end RatProg
