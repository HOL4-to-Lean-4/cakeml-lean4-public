import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCommonProgThms4

/-!
# Theorems of HOL4's `compiler_commonProg` (5 of 5)

Each theorem says that the CakeML code of a function computes the function. The tactic `code_proof` proves it: it follows the code
and uses the theorems of the functions that the code calls. Lean's kernel checks the proof.
-/

set_option linter.all false
set_option maxRecDepth 100000
set_option warn.sorry false
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
namespace compiler_commonProg
open HOL
open AstProg (DEC_TYPE LOCS_TYPE)
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (dec locs)
open backend_common (metadata)
open backend_passes (any_prog compile_tap to_bvi_all to_bvl_all to_clos_all to_data_all to_flat_all to_lab_all to_stack_all to_target_all to_word_all)
open compiler (ast_locs_to_string compile compile_error compile_main current_build_info_str error_to_str format_compiler_result help_string parse_cml_input parse_sexp_input parse_top_config)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DATALANG_PROG_TYPE FLATLANG_EXP_TYPE)
open ffi (ffiname)
open from_labProg (BACKEND_CONFIG_TYPE FFI_FFINAME_TYPE LABLANG_SEC_TYPE ML_MONADBASE_EXC_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE)
open from_stackProg (STACKLANG_PROG_TYPE)
open from_wordProg (BACKEND_PASSES_ANY_PROG_TYPE WORDLANG_PROG_TYPE)
open infer (inf_env init_config)
open inferProg (INFER_INF_ENV_TYPE TYPESYSTEM_T_TYPE)
open labLang (sec)
open misc (app_list)
open ml_monadBase (exc)
open ml_translator (Arrow BOOL CHAR LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open presLang (default_tap_config tap_config)
open primTypes (prim_tenv)
open semanticPrimitives (v)
open std_prelude (APP_LIST_TYPE OPTION_TYPE SUM_TYPE)
open typeSystem (t type_env)

theorem compiler_format_compiler_result_v_thm :
    Arrow
      (Arrow (LIST_TYPE FFI_FFINAME_TYPE) (Arrow (LIST_TYPE WORD) (Arrow (LIST_TYPE NUM) (APP_LIST_TYPE STRING_TYPE))))
      (Arrow
        (ML_MONADBASE_EXC_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))
          COMPILER_COMPILE_ERROR_TYPE)
        (PAIR_TYPE (APP_LIST_TYPE STRING_TYPE) STRING_TYPE))
      format_compiler_result compiler_format_compiler_result_v := by
  code_proof
  code_side

theorem compiler_compile_main_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE CHAR) (PAIR_TYPE (APP_LIST_TYPE STRING_TYPE) STRING_TYPE))
      compile_main compiler_compile_main_v := by
  code_proof
  code_side

theorem compiler_current_build_info_str_v_thm :
    STRING_TYPE current_build_info_str compiler_current_build_info_str_v := by
  code_value

theorem compiler_help_string_v_thm : STRING_TYPE help_string compiler_help_string_v := by
  code_value

theorem compiler_commonprog_nonzero_exit_code_for_error_msg_v_thm :
    Arrow STRING_TYPE UNIT_TYPE nonzero_exit_code_for_error_msg compiler_commonprog_nonzero_exit_code_for_error_msg_v := by
  code_proof

end compiler_commonProg
