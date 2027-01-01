import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCommonProgThms2

/-!
# Theorems of HOL4's `compiler_commonProg` (3 of 5)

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

theorem backend_passes_to_target_all_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE)
          (PAIR_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE BACKEND_PASSES_ANY_PROG_TYPE))
            (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))))))
      to_target_all backend_passes_to_target_all_v := by
  code_proof; code_side

theorem backend_passes_compile_tap_v_thm :
    Arrow ASM_ASM_CONFIG_TYPE
      (Arrow BACKEND_CONFIG_TYPE
        (Arrow (LIST_TYPE DEC_TYPE)
          (PAIR_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE)))
            (APP_LIST_TYPE STRING_TYPE))))
      compile_tap backend_passes_compile_tap_v := by
  code_proof; code_side

theorem compiler_ast_locs_to_string_v_thm :
    Arrow STRING_TYPE (Arrow (OPTION_TYPE LOCS_TYPE) STRING_TYPE) ast_locs_to_string compiler_ast_locs_to_string_v := by
  code_proof

theorem compiler_parse_cml_input_v_thm :
    Arrow (LIST_TYPE CHAR) (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse_cml_input compiler_parse_cml_input_v := by
  code_proof

theorem compiler_parse_sexp_input_v_thm :
    Arrow (LIST_TYPE CHAR) (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse_sexp_input compiler_parse_sexp_input_v := by
  code_proof

theorem compiler_recordtypeconfigseldefinferencer_config_v_thm :
    Arrow COMPILER_CONFIG_TYPE INFER_INF_ENV_TYPE compiler.config.inferencer_config
      compiler_recordtypeconfigseldefinferencer_config_v := by
  code_proof

theorem compiler_recordtypeconfigseldefbackend_config_v_thm :
    Arrow COMPILER_CONFIG_TYPE BACKEND_CONFIG_TYPE compiler.config.backend_config
      compiler_recordtypeconfigseldefbackend_config_v := by
  code_proof

theorem compiler_recordtypeconfigseldefasm_config_v_thm :
    Arrow COMPILER_CONFIG_TYPE ASM_ASM_CONFIG_TYPE compiler.config.asm_config compiler_recordtypeconfigseldefasm_config_v := by
  code_proof

theorem compiler_recordtypeconfigseldefinput_is_sexp_v_thm :
    Arrow COMPILER_CONFIG_TYPE BOOL compiler.config.input_is_sexp compiler_recordtypeconfigseldefinput_is_sexp_v := by
  code_proof

theorem compiler_recordtypeconfigseldefexclude_prelude_v_thm :
    Arrow COMPILER_CONFIG_TYPE BOOL compiler.config.exclude_prelude compiler_recordtypeconfigseldefexclude_prelude_v := by
  code_proof

theorem compiler_recordtypeconfigseldefskip_type_inference_v_thm :
    Arrow COMPILER_CONFIG_TYPE BOOL compiler.config.skip_type_inference
      compiler_recordtypeconfigseldefskip_type_inference_v := by
  code_proof

theorem compiler_recordtypeconfigseldefonly_print_types_v_thm :
    Arrow COMPILER_CONFIG_TYPE BOOL compiler.config.only_print_types compiler_recordtypeconfigseldefonly_print_types_v := by
  code_proof

theorem compiler_recordtypeconfigseldefonly_print_sexp_v_thm :
    Arrow COMPILER_CONFIG_TYPE BOOL compiler.config.only_print_sexp compiler_recordtypeconfigseldefonly_print_sexp_v := by
  code_proof

theorem compiler_recordtypeconfigseldefinferencer_config_fupd_v_thm :
    Arrow (Arrow INFER_INF_ENV_TYPE INFER_INF_ENV_TYPE) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with inferencer_config := x (compiler.config.inferencer_config x_1) })
      compiler_recordtypeconfigseldefinferencer_config_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefbackend_config_fupd_v_thm :
    Arrow (Arrow BACKEND_CONFIG_TYPE BACKEND_CONFIG_TYPE) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with backend_config := x (compiler.config.backend_config x_1) })
      compiler_recordtypeconfigseldefbackend_config_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefasm_config_fupd_v_thm :
    Arrow (Arrow ASM_ASM_CONFIG_TYPE ASM_ASM_CONFIG_TYPE) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with asm_config := x (compiler.config.asm_config x_1) })
      compiler_recordtypeconfigseldefasm_config_fupd_v := by
  code_proof

end compiler_commonProg
