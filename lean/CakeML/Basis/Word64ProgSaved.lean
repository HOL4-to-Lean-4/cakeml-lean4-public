import CakeML.Basis.Word64Prog
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.Word64Certs

noncomputable section
open Classical

namespace Word64Prog
open HOL semanticPrimitives
open ml_translator hiding Eq And

/- HOL4: (WORD --> WORD) $¬ word_1comp_v -/
theorem word_1comp_v_thm :
    Arrow (@WORD (Fin 64)) (@WORD (Fin 64)) word_1comp word_1comp_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $?? word64_xorb_v -/
theorem word64_xorb_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_xor word64_xorb_v := by mc_saved

/- HOL4: (WORD --> INT) w2i word64_tointsigned_v -/
theorem word64_tointsigned_v_thm :
    Arrow (@WORD (Fin 64)) INT w2i word64_tointsigned_v := by mc_saved

/- HOL4: (WORD --> NUM) w2n word64_toint_v -/
theorem word64_toint_v_thm :
    Arrow (@WORD (Fin 64)) NUM w2n word64_toint_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $#>>~ word64_ror_v -/
theorem word64_ror_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_ror_bv word64_ror_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $+ word64_plus_v -/
theorem word64_plus_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_add word64_plus_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $|| word64_orb_v -/
theorem word64_orb_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_or word64_orb_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $- word64_minus_v -/
theorem word64_minus_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_sub word64_minus_v := by mc_saved

/- HOL4: (WORD --> WORD --> BOOL) $<+ word64_lt_v -/
theorem word64_lt_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) BOOL) word_lo word64_lt_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $>>>~ word64_lsr_v -/
theorem word64_lsr_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_lsr_bv word64_lsr_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $<<~ word64_lsl_v -/
theorem word64_lsl_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_lsl_bv word64_lsl_v := by mc_saved

/- HOL4: (WORD --> WORD --> BOOL) $<=+ word64_le_v -/
theorem word64_le_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) BOOL) word_ls word64_le_v := by mc_saved

/- HOL4: (WORD --> WORD --> BOOL) $>+ word64_gt_v -/
theorem word64_gt_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) BOOL) word_hi word64_gt_v := by mc_saved

/- HOL4: (WORD --> WORD --> BOOL) $>=+ word64_ge_v -/
theorem word64_ge_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) BOOL) word_hs word64_ge_v := by mc_saved

/- HOL4: (NUM --> WORD) n2w word64_fromint_v -/
theorem word64_fromint_v_thm :
    Arrow NUM (@WORD (Fin 64)) n2w word64_fromint_v := by mc_saved

/- HOL4: (WORD --> WORD --> BOOL) $= word64_eq_v -/
theorem word64_eq_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) BOOL) Eq word64_eq_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $>>~ word64_asr_v -/
theorem word64_asr_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_asr_bv word64_asr_v := by mc_saved

/- HOL4: (WORD --> WORD --> WORD) $&& word64_andb_v -/
theorem word64_andb_v_thm :
    Arrow (@WORD (Fin 64)) (Arrow (@WORD (Fin 64)) (@WORD (Fin 64))) word_and word64_andb_v := by mc_saved

/- HOL4: (WORD8 --> WORD8 --> WORD8 --> WORD8 --> WORD8 --> WORD8 --> WORD8 --> WORD8 --> WORD) concat_all concat_all_v -/
theorem concat_all_v_thm :
    Arrow (@WORD (Fin 8)) (Arrow (@WORD (Fin 8)) (Arrow (@WORD (Fin 8)) (Arrow (@WORD (Fin 8))
      (Arrow (@WORD (Fin 8)) (Arrow (@WORD (Fin 8)) (Arrow (@WORD (Fin 8))
      (Arrow (@WORD (Fin 8)) (@WORD (Fin 64)))))))))
      concat_all concat_all_v := by mc_saved

end Word64Prog
