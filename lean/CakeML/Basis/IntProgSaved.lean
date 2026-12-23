import CakeML.Basis.IntProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.IntCerts

noncomputable section
open Classical

namespace IntProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude

/- HOL4: (INT --> STRING_TYPE) toString tostring_v -/
theorem tostring_v_thm :
    Arrow INT STRING_TYPE mlint.toString tostring_v := by mc_saved

/- HOL4: PRECONDITION (tochar_side v1) ⊢ (Eq NUM v1 --> CHAR) toChar tochar_v -/
theorem tochar_v_thm (v1 : Nat) (h : PRECONDITION (tochar_side v1)) :
    Arrow (ml_translator.Eq NUM v1) CHAR mlint.toChar tochar_v := by mc_saved

/- HOL4: NUM padLen_DEC padlen_dec_v -/
theorem padlen_dec_v_thm :
    NUM mlint.padLen_DEC padlen_dec_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM --> LIST_TYPE CHAR --> LIST_TYPE CHAR) num_to_chars num_to_chars_v -/
theorem num_to_chars_v_thm :
    Arrow NUM (Arrow NUM (Arrow NUM (Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR))))
      mlint.num_to_chars num_to_chars_v := by mc_saved

/- HOL4: (NUM --> NUM --> NUM) num_gcd num_gcd_v -/
theorem num_gcd_v_thm :
    Arrow NUM (Arrow NUM NUM) mlint.num_gcd num_gcd_v := by mc_saved

/- HOL4: NUM maxSmall_DEC maxsmall_dec_v -/
theorem maxsmall_dec_v_thm :
    NUM mlint.maxSmall_DEC maxsmall_dec_v := by mc_saved

/- HOL4: (INT --> INT) numeric_negate int_uminus_v -/
theorem int_uminus_v_thm :
    Arrow INT INT Int.neg int_uminus_v := by mc_saved

/- HOL4: (CHAR --> INT --> STRING_TYPE) int_to_string int_to_string_v -/
theorem int_to_string_v_thm :
    Arrow CHAR (Arrow INT STRING_TYPE) mlint.int_to_string int_to_string_v := by mc_saved

/- HOL4: (INT --> INT --> INT) $* int_times_v -/
theorem int_times_v_thm :
    Arrow INT (Arrow INT INT) (fun x y : Int => x * y) int_times_v := by mc_saved

/- HOL4: PRECONDITION (v2 ≠ 0) ⊢ (Eq INT v1 --> Eq INT v2 --> INT) $rem int_rem_v -/
theorem int_rem_v_thm (v1 : Int) (v2 : Int) (h : PRECONDITION (v2 ≠ 0)) :
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_rem int_rem_v := by mc_saved

/- HOL4: PRECONDITION (v2 ≠ 0) ⊢ (Eq INT v1 --> Eq INT v2 --> INT) $quot int_quot_v -/
theorem int_quot_v_thm (v1 : Int) (v2 : Int) (h : PRECONDITION (v2 ≠ 0)) :
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_quot int_quot_v := by mc_saved

/- HOL4: (INT --> INT --> INT) $+ int_plus_v -/
theorem int_plus_v_thm :
    Arrow INT (Arrow INT INT) (fun x y : Int => x + y) int_plus_v := by mc_saved

/- HOL4: PRECONDITION (v2 ≠ 0) ⊢ (Eq INT v1 --> Eq INT v2 --> INT) $% int_mod_v -/
theorem int_mod_v_thm (v1 : Int) (v2 : Int) (h : PRECONDITION (v2 ≠ 0)) :
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_mod int_mod_v := by mc_saved

/- HOL4: (INT --> INT --> INT) $- int_minus_v -/
theorem int_minus_v_thm :
    Arrow INT (Arrow INT INT) (fun x y : Int => x - y) int_minus_v := by mc_saved

/- HOL4: (INT --> INT --> BOOL) $< int_lt_v -/
theorem int_lt_v_thm :
    Arrow INT (Arrow INT BOOL) (fun x y : Int => x < y) int_lt_v := by mc_saved

/- HOL4: (INT --> INT --> BOOL) $<= int_le_v -/
theorem int_le_v_thm :
    Arrow INT (Arrow INT BOOL) (fun x y : Int => x ≤ y) int_le_v := by mc_saved

/- HOL4: (INT --> INT --> BOOL) $> int_gt_v -/
theorem int_gt_v_thm :
    Arrow INT (Arrow INT BOOL) (fun x y : Int => x > y) int_gt_v := by mc_saved

/- HOL4: (INT --> INT --> BOOL) $>= int_ge_v -/
theorem int_ge_v_thm :
    Arrow INT (Arrow INT BOOL) (fun x y : Int => x ≥ y) int_ge_v := by mc_saved

/- HOL4: (INT --> INT --> INT) int_gcd int_gcd_v -/
theorem int_gcd_v_thm :
    Arrow INT (Arrow INT INT) mlint.int_gcd int_gcd_v := by mc_saved

/- HOL4: PRECONDITION (v2 ≠ 0) ⊢ (Eq INT v1 --> Eq INT v2 --> INT) $/ int_div_v -/
theorem int_div_v_thm (v1 : Int) (v2 : Int) (h : PRECONDITION (v2 ≠ 0)) :
    Arrow (ml_translator.Eq INT v1) (Arrow (ml_translator.Eq INT v2) INT) HOL.int_div int_div_v := by mc_saved

/- HOL4: (INT --> INT --> ORDERING_TYPE) int_cmp int_cmp_v -/
theorem int_cmp_v_thm :
    Arrow INT (Arrow INT ORDERING_TYPE) mlint.int_cmp int_cmp_v := by mc_saved

/- HOL4: (STRING_TYPE --> OPTION_TYPE INT) fromString fromstring_v -/
theorem fromstring_v_thm :
    Arrow STRING_TYPE (OPTION_TYPE INT) mlint.fromString fromstring_v := by mc_saved

/- HOL4: (STRING_TYPE --> INT) fromString_unsafe fromstring_unsafe_v -/
theorem fromstring_unsafe_v_thm :
    Arrow STRING_TYPE INT mlint.fromString_unsafe fromstring_unsafe_v := by mc_saved

/- HOL4: (STRING_TYPE --> OPTION_TYPE NUM) fromNatString fromnatstring_v -/
theorem fromnatstring_v_thm :
    Arrow STRING_TYPE (OPTION_TYPE NUM) mlint.fromNatString fromnatstring_v := by mc_saved

/- HOL4: PRECONDITION (fromchars_side v7 v8) ⊢ (Eq NUM v7 --> Eq STRING_TYPE v8 --> OPTION_TYPE NUM) fromChars fromchars_v -/
theorem fromchars_v_thm (v7 : Nat) (v8 : mlstring.mlstring) (h : PRECONDITION (fromchars_side v7 v8)) :
    Arrow (ml_translator.Eq NUM v7) (Arrow (ml_translator.Eq STRING_TYPE v8) (OPTION_TYPE NUM))
      mlint.fromChars fromchars_v := by mc_saved

/- HOL4: PRECONDITION (fromchars_unsafe_side v4 v5) ⊢ (Eq NUM v4 --> Eq STRING_TYPE v5 --> NUM) fromChars_unsafe fromchars_unsafe_v -/
theorem fromchars_unsafe_v_thm (v4 : Nat) (v5 : mlstring.mlstring)
    (h : PRECONDITION (fromchars_unsafe_side v4 v5)) :
    Arrow (ml_translator.Eq NUM v4) (Arrow (ml_translator.Eq STRING_TYPE v5) NUM)
      mlint.fromChars_unsafe fromchars_unsafe_v := by mc_saved

/- HOL4: PRECONDITION (fromchars_range_side v6 v7 v8) ⊢ (Eq NUM v6 --> Eq NUM v7 --> Eq STRING_TYPE v8 --> OPTION_TYPE NUM) fromChars_range fromchars_range_v -/
theorem fromchars_range_v_thm (v6 : Nat) (v7 : Nat) (v8 : mlstring.mlstring)
    (h : PRECONDITION (fromchars_range_side v6 v7 v8)) :
    Arrow (ml_translator.Eq NUM v6) (Arrow (ml_translator.Eq NUM v7)
      (Arrow (ml_translator.Eq STRING_TYPE v8) (OPTION_TYPE NUM)))
      mlint.fromChars_range fromchars_range_v := by mc_saved

/- HOL4: PRECONDITION (fromchars_range_unsafe_side v1 v2 v3) ⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq STRING_TYPE v3 --> NUM) fromChars_range_unsafe fromchars_range_unsafe_v -/
theorem fromchars_range_unsafe_v_thm (v1 : Nat) (v2 : Nat) (v3 : mlstring.mlstring)
    (h : PRECONDITION (fromchars_range_unsafe_side v1 v2 v3)) :
    Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v2)
      (Arrow (ml_translator.Eq STRING_TYPE v3) NUM))
      mlint.fromChars_range_unsafe fromchars_range_unsafe_v := by mc_saved

/- HOL4: (CHAR --> OPTION_TYPE NUM) fromChar fromchar_v -/
theorem fromchar_v_thm :
    Arrow CHAR (OPTION_TYPE NUM) mlint.fromChar fromchar_v := by mc_saved

/- HOL4: (CHAR --> NUM) fromChar_unsafe fromchar_unsafe_v -/
theorem fromchar_unsafe_v_thm :
    Arrow CHAR NUM mlint.fromChar_unsafe fromchar_unsafe_v := by mc_saved

/- HOL4: NUM exp_for_dec_enc exp_for_dec_enc_v -/
theorem exp_for_dec_enc_v_thm :
    NUM mlint.exp_for_dec_enc exp_for_dec_enc_v := by mc_saved

/- HOL4: (INT --> INT) ABS abs_v -/
theorem abs_v_thm :
    Arrow INT INT HOL.ABS abs_v := by mc_saved

end IntProg
