import CakeML.Basis.CharProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.CharCerts

noncomputable section
open Classical

namespace CharProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude

/- HOL4: VECTOR_TYPE (OPTION_TYPE CHAR) some_chars_vector some_chars_vector_v -/
theorem some_chars_vector_v_thm :
    VECTOR_TYPE (OPTION_TYPE CHAR) some_chars_vector some_chars_vector_v := by mc_saved

/- HOL4: (CHAR --> OPTION_TYPE CHAR) some_char some_char_v -/
theorem some_char_v_thm :
    Arrow CHAR (OPTION_TYPE CHAR) some_char some_char_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isUpper isupper_v -/
theorem isupper_v_thm :
    Arrow CHAR BOOL HOL.isUpper isupper_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isSpace isspace_v -/
theorem isspace_v_thm :
    Arrow CHAR BOOL HOL.isSpace isspace_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isLower islower_v -/
theorem islower_v_thm :
    Arrow CHAR BOOL HOL.isLower islower_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isDigit isdigit_v -/
theorem isdigit_v_thm :
    Arrow CHAR BOOL HOL.isDigit isdigit_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isAlphaNum isalphanum_v -/
theorem isalphanum_v_thm :
    Arrow CHAR BOOL HOL.isAlphaNum isalphanum_v := by mc_saved

/- HOL4: (CHAR --> BOOL) isAlpha isalpha_v -/
theorem isalpha_v_thm :
    Arrow CHAR BOOL HOL.isAlpha isalpha_v := by mc_saved

/- HOL4: (STRING_TYPE --> CHAR --> BOOL) contains contains_v -/
theorem contains_v_thm :
    Arrow STRING_TYPE (Arrow CHAR BOOL) mlstring.contains contains_v := by mc_saved

/- HOL4: (CHAR --> NUM) ORD char_ord_v -/
theorem char_ord_v_thm :
    Arrow CHAR NUM HOL.ORD char_ord_v := by mc_saved

/- HOL4: (CHAR --> CHAR --> BOOL) char_lt char_lt_v -/
theorem char_lt_v_thm :
    Arrow CHAR (Arrow CHAR BOOL) HOL.char_lt char_lt_v := by mc_saved

/- HOL4: (CHAR --> CHAR --> BOOL) char_le char_le_v -/
theorem char_le_v_thm :
    Arrow CHAR (Arrow CHAR BOOL) HOL.char_le char_le_v := by mc_saved

/- HOL4: (CHAR --> CHAR --> BOOL) char_gt char_gt_v -/
theorem char_gt_v_thm :
    Arrow CHAR (Arrow CHAR BOOL) HOL.char_gt char_gt_v := by mc_saved

/- HOL4: (CHAR --> CHAR --> BOOL) char_ge char_ge_v -/
theorem char_ge_v_thm :
    Arrow CHAR (Arrow CHAR BOOL) HOL.char_ge char_ge_v := by mc_saved

/- HOL4: (WORD8 --> CHAR) word8_to_char char_frombyte_v -/
theorem char_frombyte_v_thm :
    Arrow (@WORD (Fin 8)) CHAR mlstring.word8_to_char char_frombyte_v := by mc_saved

/- HOL4: (CHAR --> CHAR --> BOOL) $= char_eq_v -/
theorem char_eq_v_thm :
    Arrow CHAR (Arrow CHAR BOOL) Eq char_eq_v := by mc_saved

/- HOL4: PRECONDITION (v1 < 256) ⊢ (Eq NUM v1 --> CHAR) CHR char_chr_v -/
theorem char_chr_v_thm (v1 : Nat) (h : PRECONDITION (v1 < 256)) :
    Arrow (ml_translator.Eq NUM v1) CHAR HOL.CHR char_chr_v := by mc_saved

end CharProg
