import CakeML.Basis.Word8Prog
import CakeML.Aux.MCUPartB.Rules

open Classical
noncomputable section

namespace Word8Prog

open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: ⊢ (WORD8 --> WORD8) $¬ word_1comp_v -/
theorem word_1comp_v_thm :
    Arrow WORD8 WORD8 word_1comp word_1comp_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => congrE (xor8E (varE rfl hu) (lit8 _)) (word_1comp_eq x).symm

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $?? word8_xorb_v -/
theorem word8_xorb_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_xor word8_xorb_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => xor8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> INT) w2i word8_tointsigned_v -/
theorem word8_tointsigned_v_thm :
    Arrow WORD8 INT w2i word8_tointsigned_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => w2iE (varE rfl hu)

/- HOL4: ⊢ (WORD8 --> NUM) w2n word8_toint_v -/
theorem word8_toint_v_thm :
    Arrow WORD8 NUM w2n word8_toint_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => w2nE (varE rfl hu)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $#>>~ word8_ror_v -/
theorem word8_ror_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_ror_bv word8_ror_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => ror8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $+ word8_plus_v -/
theorem word8_plus_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_add word8_plus_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => add8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $|| word8_orb_v -/
theorem word8_orb_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_or word8_orb_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => or8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $- word8_minus_v -/
theorem word8_minus_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_sub word8_minus_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => sub8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> BOOL) $<+ word8_lt_v -/
theorem word8_lt_v_thm :
    Arrow WORD8 (Arrow WORD8 BOOL) word_lo word8_lt_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => lo8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $>>>~ word8_lsr_v -/
theorem word8_lsr_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_lsr_bv word8_lsr_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => lsr8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $<<~ word8_lsl_v -/
theorem word8_lsl_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_lsl_bv word8_lsl_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => lsl8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> BOOL) $<=+ word8_le_v -/
theorem word8_le_v_thm :
    Arrow WORD8 (Arrow WORD8 BOOL) word_ls word8_le_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => ls8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> BOOL) $>+ word8_gt_v -/
theorem word8_gt_v_thm :
    Arrow WORD8 (Arrow WORD8 BOOL) word_hi word8_gt_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => lo8E (varE rfl hw) (varE rfl hu)

/- HOL4: ⊢ (WORD8 --> WORD8 --> BOOL) $>=+ word8_ge_v -/
theorem word8_ge_v_thm :
    Arrow WORD8 (Arrow WORD8 BOOL) word_hs word8_ge_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => ls8E (varE rfl hw) (varE rfl hu)

/- HOL4: ⊢ (NUM --> WORD8) n2w word8_fromint_v -/
theorem word8_fromint_v_thm :
    Arrow NUM WORD8 n2w word8_fromint_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => n2wE (varE rfl hu)

/- HOL4: ⊢ (CHAR --> WORD8) char_to_word8 word8_fromchar_v -/
theorem word8_fromchar_v_thm :
    Arrow CHAR WORD8 mlstring.char_to_word8 word8_fromchar_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => Eval_char_to_word8 _ _ x (varE rfl hu)

/- HOL4: ⊢ (WORD8 --> WORD8 --> BOOL) $= word8_eq_v -/
theorem word8_eq_v_thm :
    Arrow WORD8 (Arrow WORD8 BOOL) Eq word8_eq_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => eq8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $>>~ word8_asr_v -/
theorem word8_asr_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_asr_bv word8_asr_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => asr8E (varE rfl hu) (varE rfl hw)

/- HOL4: ⊢ (WORD8 --> WORD8 --> WORD8) $&& word8_andb_v -/
theorem word8_andb_v_thm :
    Arrow WORD8 (Arrow WORD8 WORD8) word_and word8_andb_v := by
  open Aux.M7PartE Aux.MCUPartB in
  exact clA fun x u hu => funA fun y w hw => and8E (varE rfl hu) (varE rfl hw)

end Word8Prog
