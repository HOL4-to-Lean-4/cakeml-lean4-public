import CakeML.Compiler.Bootstrap.Translation.Proofs.MainValues
import CakeML.Compiler.Bootstrap.Translation.Proofs.MainEvalSteps
import CakeML.Compiler.Bootstrap.Translation.Proofs.MainEvalCode
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCommonProgThms3
import CakeML.Translator.CodeProofTac
import CakeML.Aux.MCUPartA.Rules
import CakeML.Basis.ListProgSaved
import CakeML.Basis.StringProgSaved
/-!
# Eight certificates of HOL4's `compiler_mainProg` that `compiler_replProof` uses

`MainValues` has the three constant values; the five functions are here. `code_proof` follows the code of each function and uses the certificates of the functions that it calls.
-/
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open HOL ast AstProg compiler_mainProg from_labProg inferProg ml_translator printingProg std_prelude
open Aux.CodeProof
code_rel mlstring.mlstring ml_translator.STRING_TYPE
code_rel Sum std_prelude.SUM_TYPE
code_rel List ml_translator.LIST_TYPE
code_rel Prod ml_translator.PAIR_TYPE
code_rel Option std_prelude.OPTION_TYPE
code_rel Nat ml_translator.NUM
namespace compiler_mainProg
theorem compiler_mainprog_bitmap_to_word64_v_thm : Arrow ml_translator.NUM ml_translator.WORD bitmap_to_word64 compiler_mainprog_bitmap_to_word64_v := by
  code_proof
theorem ws_to_chars_v_thm : Arrow (LIST_TYPE ml_translator.WORD) (LIST_TYPE ml_translator.CHAR) semanticPrimitives.ws_to_chars semanticprimitives_ws_to_chars_v := ws_to_chars_cert
theorem word_to_word_full_compile_single_for_eval_v_thm :
    Arrow ml_translator.NUM (Arrow ml_translator.BOOL (Arrow ml_translator.NUM (Arrow ml_translator.NUM
      (Arrow ag32Prog.ASM_ASM_CONFIG_TYPE
        (Arrow (PAIR_TYPE (PAIR_TYPE ml_translator.NUM (PAIR_TYPE ml_translator.NUM
              (PAIR_TYPE from_wordProg.WORDLANG_PROG_TYPE explorerProg.BACKEND_COMMON_METADATA_TYPE)))
            (OPTION_TYPE (hol_baseProg.SPTREE_SPT_TYPE ml_translator.NUM)))
          (PAIR_TYPE ml_translator.NUM (PAIR_TYPE ml_translator.NUM
            (PAIR_TYPE from_wordProg.WORDLANG_PROG_TYPE explorerProg.BACKEND_COMMON_METADATA_TYPE))))))))
      word_to_word.full_compile_single_for_eval word_to_word_full_compile_single_for_eval_v := full_compile_single_cert
/- HOL4: (COMPILER_MAINPROG_COMPILER_HOST_TYPE --> PAIR_TYPE (PAIR_TYPE NUM NUM) (PAIR_TYPE BACKEND_CONFIG_TYPE (LIST_TYPE DEC_TYPE)) -->
   OPTION_TYPE (PAIR_TYPE BACKEND_CONFIG_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE WORD)))) compiler_for_eval compiler_mainprog_compiler_for_eval_v -/
theorem compiler_mainprog_compiler_for_eval_v_thm :
    Arrow COMPILER_MAINPROG_COMPILER_HOST_TYPE
      (Arrow (PAIR_TYPE (PAIR_TYPE NUM NUM) (PAIR_TYPE BACKEND_CONFIG_TYPE (LIST_TYPE DEC_TYPE)))
        (OPTION_TYPE (PAIR_TYPE BACKEND_CONFIG_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE WORD)))))
      compiler_for_eval compiler_mainprog_compiler_for_eval_v := by
  rw [forEval_eq]
  code_proof
  all_goals first | infer_instance | exact ⟨by assumption⟩ | exact (eq_true (Int.le_refl 0)).symm | exact (eq_false (Int.lt_irrefl 0)).symm | rfl

/- HOL4: (STRING_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse_cakeml_syntax compiler_mainprog_parse_cakeml_syntax_v -/
theorem compiler_mainprog_parse_cakeml_syntax_v_thm :
    Arrow STRING_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse_cakeml_syntax compiler_mainprog_parse_cakeml_syntax_v := by
  code_proof

/- HOL4: (LIST_TYPE STRING_TYPE --> STRING_TYPE) boot_marker compiler_mainprog_boot_marker_v -/
theorem compiler_mainprog_boot_marker_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE boot_marker compiler_mainprog_boot_marker_v := by
  code_proof
  exact Aux.MCUPartA.eqString

/- HOL4: (PAIR_TYPE TYPES TYPES --> TYPES) roll_back repl_check_and_tweak_roll_back_v
   where TYPES = PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) -/
theorem repl_check_and_tweak_roll_back_v_thm :
    Arrow
      (PAIR_TYPE (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM))
        (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM)))
      (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM)) repl_check_and_tweak.roll_back
      repl_check_and_tweak_roll_back_v := by
  code_proof

/- HOL4: (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE TYPES STRING_TYPE) --> SUM_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE DEC_TYPE) TYPES))
   check_and_tweak repl_check_and_tweak_check_and_tweak_v -/
theorem repl_check_and_tweak_check_and_tweak_v_thm :
    Arrow
      (PAIR_TYPE (LIST_TYPE DEC_TYPE)
        (PAIR_TYPE (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM)) STRING_TYPE))
      (SUM_TYPE STRING_TYPE
        (PAIR_TYPE (LIST_TYPE DEC_TYPE) (PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM))))
      repl_check_and_tweak.check_and_tweak repl_check_and_tweak_check_and_tweak_v := by
  code_proof

end compiler_mainProg
