import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCommonProgThms3

/-!
# Theorems of HOL4's `compiler_commonProg` (4 of 5)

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

theorem compiler_recordtypeconfigseldefinput_is_sexp_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with input_is_sexp := x (compiler.config.input_is_sexp x_1) })
      compiler_recordtypeconfigseldefinput_is_sexp_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefexclude_prelude_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with exclude_prelude := x (compiler.config.exclude_prelude x_1) })
      compiler_recordtypeconfigseldefexclude_prelude_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefskip_type_inference_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with skip_type_inference := x (compiler.config.skip_type_inference x_1) })
      compiler_recordtypeconfigseldefskip_type_inference_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefonly_print_types_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with only_print_types := x (compiler.config.only_print_types x_1) })
      compiler_recordtypeconfigseldefonly_print_types_fupd_v := by
  code_proof

theorem compiler_recordtypeconfigseldefonly_print_sexp_fupd_v_thm :
    Arrow (Arrow BOOL BOOL) (Arrow COMPILER_CONFIG_TYPE COMPILER_CONFIG_TYPE)
      (fun x x_1 => { x_1 with only_print_sexp := x (compiler.config.only_print_sexp x_1) })
      compiler_recordtypeconfigseldefonly_print_sexp_fupd_v := by
  code_proof

theorem compiler_compile_v_thm :
    Arrow COMPILER_CONFIG_TYPE
      (Arrow (LIST_TYPE DEC_TYPE)
        (Arrow (LIST_TYPE CHAR)
          (PAIR_TYPE
            (ML_MONADBASE_EXC_TYPE (PAIR_TYPE (LIST_TYPE WORD) (PAIR_TYPE (LIST_TYPE NUM) BACKEND_CONFIG_TYPE))
              COMPILER_COMPILE_ERROR_TYPE)
            (APP_LIST_TYPE STRING_TYPE))))
      compile compiler_compile_v := by
  code_proof

theorem typesystem_recordtypetype_envseldefv_v_thm :
    Arrow TYPESYSTEM_TYPE_ENV_TYPE (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM TYPESYSTEM_T_TYPE))
      type_env.v typesystem_recordtypetype_envseldefv_v := by
  code_proof

theorem typesystem_recordtypetype_envseldefc_v_thm :
    Arrow TYPESYSTEM_TYPE_ENV_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
        (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)))
      type_env.c typesystem_recordtypetype_envseldefc_v := by
  code_proof

theorem typesystem_recordtypetype_envseldeft_v_thm :
    Arrow TYPESYSTEM_TYPE_ENV_TYPE
      (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)) type_env.t
      typesystem_recordtypetype_envseldeft_v := by
  code_proof

theorem typesystem_recordtypetype_envseldefv_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM TYPESYSTEM_T_TYPE))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE NUM TYPESYSTEM_T_TYPE)))
      (Arrow TYPESYSTEM_TYPE_ENV_TYPE TYPESYSTEM_TYPE_ENV_TYPE) (fun x x_1 => { x_1 with v := x (type_env.v x_1) })
      typesystem_recordtypetype_envseldefv_fupd_v := by
  code_proof

theorem typesystem_recordtypetype_envseldefc_fupd_v_thm :
    Arrow
      (Arrow
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM)))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
          (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE (LIST_TYPE TYPESYSTEM_T_TYPE) NUM))))
      (Arrow TYPESYSTEM_TYPE_ENV_TYPE TYPESYSTEM_TYPE_ENV_TYPE) (fun x x_1 => { x_1 with c := x (type_env.c x_1) })
      typesystem_recordtypetype_envseldefc_fupd_v := by
  code_proof

theorem typesystem_recordtypetype_envseldeft_fupd_v_thm :
    Arrow
      (Arrow (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE))
        (NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) TYPESYSTEM_T_TYPE)))
      (Arrow TYPESYSTEM_TYPE_ENV_TYPE TYPESYSTEM_TYPE_ENV_TYPE) (fun x x_1 => { x_1 with t := x (type_env.t x_1) })
      typesystem_recordtypetype_envseldeft_fupd_v := by
  code_proof

theorem primtypes_prim_tenv_v_thm : TYPESYSTEM_TYPE_ENV_TYPE prim_tenv primtypes_prim_tenv_v := by
  code_value

theorem infer_init_config_v_thm : INFER_INF_ENV_TYPE init_config infer_init_config_v := by
  code_value

theorem compiler_error_to_str_v_thm :
    Arrow COMPILER_COMPILE_ERROR_TYPE STRING_TYPE error_to_str compiler_error_to_str_v := by
  code_proof
  code_side

theorem compiler_parse_top_config_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (SUM_TYPE (PAIR_TYPE BOOL (PAIR_TYPE BOOL (PAIR_TYPE BOOL (PAIR_TYPE BOOL (PAIR_TYPE BOOL BOOL))))) STRING_TYPE)
      parse_top_config compiler_parse_top_config_v := by
  code_proof
  code_side

end compiler_commonProg
