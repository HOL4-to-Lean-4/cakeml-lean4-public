import CakeML.Compiler.Bootstrap.Translation.Generated.CompilerCommonProg2
import CakeML.Compiler.Bootstrap.Translation.CharList
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace compiler_commonProg
open HOL
open ag32Prog (ASM_ASM_CONFIG_TYPE)
open asm (asm_config)
open ast (Aalloc Andalso App Arith Aw8alloc CharT Compare Con Equality FFI Fun Ident If Implode IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Pcon Pvar RoundDown StrLit Strcat Strlen Strsub Test Word8 arith div_round exp lop op opb pat prim_type test)
open compiler (compile_error current_build_info_str help_string)
open from_labProg (BACKEND_CONFIG_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE)
open infer (inf_env init_config)
open inferProg (INFER_INF_ENV_TYPE TYPESYSTEM_T_TYPE)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open presLang (default_tap_config tap_config)
open primTypes (prim_tenv)
open printingProg (printingProg_env_40)
open semanticPrimitives (Closure Conv TypeStamp sem_env stamp state store_v v)
open typeSystem (t type_env)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
/- HOL4: ∀x_8_x1_1_ x_7_x1_2_ x_6_x1_3_ x_5_x1_4_ x_4_x1_5_ x_3_x1_6_ x_2_x1_7_ x_1_x1_8_ v.
    COMPILER_CONFIG_TYPE (config x_8_x1_1_ x_7_x1_2_ x_6_x1_3_ x_5_x1_4_ x_4_x1_5_ x_3_x1_6_ x_2_x1_7_ x_1_x1_8_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8.
      v = Conv (SOME (TypeStamp «Recordtypeconfig» 184 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8] ∧
      INFER_INF_ENV_TYPE x_8_x1_1_ v1_1 ∧ BACKEND_CONFIG_TYPE x_7_x1_2_ v1_2 ∧ ASM_ASM_CONFIG_TYPE x_6_x1_3_ v1_3 ∧
      BOOL x_5_x1_4_ v1_4 ∧ BOOL x_4_x1_5_ v1_5 ∧ BOOL x_3_x1_6_ v1_6 ∧ BOOL x_2_x1_7_ v1_7 ∧ BOOL x_1_x1_8_ v1_8 -/
def COMPILER_CONFIG_TYPE : compiler.config → semanticPrimitives.v → Prop
  | {
  inferencer_config := x_8_x1_1_, backend_config := x_7_x1_2_, asm_config := x_6_x1_3_, input_is_sexp := x_5_x1_4_,
  exclude_prelude := x_4_x1_5_, skip_type_inference := x_3_x1_6_, only_print_types := x_2_x1_7_,
  only_print_sexp := x_1_x1_8_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypeconfig")) 184 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8] ∧
        INFER_INF_ENV_TYPE x_8_x1_1_ v1_1 ∧
          BACKEND_CONFIG_TYPE x_7_x1_2_ v1_2 ∧
            ASM_ASM_CONFIG_TYPE x_6_x1_3_ v1_3 ∧
              BOOL x_5_x1_4_ v1_4 ∧ BOOL x_4_x1_5_ v1_5 ∧ BOOL x_3_x1_6_ v1_6 ∧ BOOL x_2_x1_7_ v1_7 ∧ BOOL x_1_x1_8_ v1_8

/- HOL4: compiler_commonProg_env_44 =
  write «compiler_format_compiler_result» compiler_format_compiler_result_v compiler_commonProg_env_43 -/
def compiler_commonProg_env_44 : sem_env v :=
  write (implode (lit "compiler_format_compiler_result")) compiler_format_compiler_result_v compiler_commonProg_env_43

/- HOL4: compiler_compile_main_v =
  Closure (merge_env compiler_commonProg_env_44 init_env) «v33»
    (Fun «v34»
       (Let (SOME «v32») (App Opapp [Var (Short «compiler_common_parse_target»); Var (Short «v33»)])
          (Let (SOME «v31»)
             (App Opapp [Var (Long «compilerProg» (Short «compiler_parse_top_config»)); Var (Short «v33»)])
             (Mat (Var (Short «v32»))
                [(Pcon (SOME (Short «Inl»)) [Pvar «v29»],
                  Mat (Var (Short «v31»))
                    [(Pcon (SOME (Short «Inl»)) [Pvar «v27»],
                      Mat (Var (Short «v27»))
                        [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                          Mat (Var (Short «v25»))
                            [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                              Mat (Var (Short «v23»))
                                [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                  Mat (Var (Short «v21»))
                                    [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                      Mat (Var (Short «v19»))
                                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                          Mat (Var (Short «v29»))
                                            [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                              Mat (Var (Short «v15»))
                                                [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                  Let (SOME «v12»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «compiler_common_extend_conf»); Var (Short «v33»)];
                                                        Var (Short «v16»)])
                                                    (Mat (Var (Short «v12»))
                                                       [(Pcon (SOME (Short «Inl»)) [Pvar «v10»],
                                                         Let (SOME «v9»)
                                                           (Con (SOME (Long «compilerProg» (Short «Recordtypeconfig»)))
                                                              [Var (Long «compilerProg» (Short «infer_init_config»));
                                                               Var (Short «v10»); Var (Short «v13»); Var (Short «v26»);
                                                               Var (Short «v24»); Var (Short «v22»); Var (Short «v20»);
                                                               Var (Short «v18»)])
                                                           (Mat
                                                              (App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [Var
                                                                          (Long «compilerProg»
                                                                             (Short «compiler_compile»));
                                                                        Var (Short «v9»)];
                                                                     Var (Long «basis_defProg» (Short «basis»))];
                                                                  Var (Short «v34»)])
                                                              [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                                Mat (Var (Short «v8»))
                                                                  [(Pcon (SOME (Short «M_success»)) [Pvar «v5»],
                                                                    Mat (Var (Short «v5»))
                                                                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                                        Mat (Var (Short «v3»))
                                                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                                            Con NONE
                                                                              [App Opapp
                                                                                 [App Opapp
                                                                                    [Var
                                                                                       (Short
                                                                                          «compiler_common_add_tap_output»);
                                                                                     Var (Short «v7»)];
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                       [App Opapp
                                                                                          [App Opapp
                                                                                             [App Opapp
                                                                                                [App Opapp
                                                                                                   [App Opapp
                                                                                                      [Var (Short «v14»);
                                                                                                       App Opapp
                                                                                                         [Var
                                                                                                            (Short
                                                                                                               «backend_ffinames_to_string_list»);
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                               [Var
                                                                                                                  (Short
                                                                                                                     «misc_the»);
                                                                                                                Con
                                                                                                                  (SOME
                                                                                                                     (Short
                                                                                                                        «[]»))
                                                                                                                  []];
                                                                                                             App Opapp
                                                                                                               [Var
                                                                                                                  (Long
                                                                                                                     «from_labProg»
                                                                                                                     (Short
                                                                                                                        «lab_to_target_recordtypeconfigseldefffi_names»));
                                                                                                                App
                                                                                                                  Opapp
                                                                                                                  [Var
                                                                                                                     (Long
                                                                                                                        «from_labProg»
                                                                                                                        (Short
                                                                                                                           «backend_recordtypeconfigseldeflab_conf»));
                                                                                                                   Var
                                                                                                                     (Short
                                                                                                                        «v1»)]]]]];
                                                                                                    Var (Short «v4»)];
                                                                                                 Var (Short «v2»)];
                                                                                              App Opapp
                                                                                                [Var
                                                                                                   (Long «from_labProg»
                                                                                                      (Short
                                                                                                         «backend_recordtypeconfigseldefsymbols»));
                                                                                                 Var (Short «v1»)]];
                                                                                           App Opapp
                                                                                             [Var
                                                                                                (Long «from_labProg»
                                                                                                   (Short
                                                                                                      «backend_recordtypeconfigseldefexported»));
                                                                                              Var (Short «v1»)]];
                                                                                        Var (Short «v17»)];
                                                                                     App (Test (Compare Lt) IntT)
                                                                                       [Lit (IntLit 0); Lit (IntLit 0)]]];
                                                                               Lit (StrLit «»)])])]);
                                                                   (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                                                                    Con NONE
                                                                      [App Opapp
                                                                         [App Opapp
                                                                            [Var
                                                                               (Short «compiler_common_add_tap_output»);
                                                                             Var (Short «v7»)];
                                                                          Con (SOME (Short «List»))
                                                                            [Con (SOME (Short «[]»)) []]];
                                                                       App Opapp
                                                                         [Var
                                                                            (Long «compilerProg»
                                                                               (Short «compiler_error_to_str»));
                                                                          Var (Short «v6»)]])])]));
                                                        (Pcon (SOME (Short «Inr»)) [Pvar «v11»],
                                                         Con NONE
                                                           [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                                                            App Opapp
                                                              [Var (Long «compilerProg» (Short «compiler_error_to_str»));
                                                               Con (SOME (Long «compilerProg» (Short «Configerror»)))
                                                                 [App Opapp
                                                                    [Var (Short «compiler_common_get_err_str»);
                                                                     Var (Short «v12»)]]]])]))])])])])])])]);
                     (Pcon (SOME (Short «Inr»)) [Pvar «v28»],
                      Con NONE
                        [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                         App Opapp
                           [Var (Long «compilerProg» (Short «compiler_error_to_str»));
                            Con (SOME (Long «compilerProg» (Short «Configerror»)))
                              [App Strcat
                                 [Con (SOME (Short «::»))
                                    [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v32»)];
                                     Con (SOME (Short «::»))
                                       [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v31»)];
                                        Con (SOME (Short «[]»)) []]]]]]])]);
                 (Pcon (SOME (Short «Inr»)) [Pvar «v30»],
                  Con NONE
                    [Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []];
                     App Opapp
                       [Var (Long «compilerProg» (Short «compiler_error_to_str»));
                        Con (SOME (Long «compilerProg» (Short «Configerror»)))
                          [App Strcat
                             [Con (SOME (Short «::»))
                                [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v32»)];
                                 Con (SOME (Short «::»))
                                   [App Opapp [Var (Short «compiler_common_get_err_str»); Var (Short «v31»)];
                                    Con (SOME (Short «[]»)) []]]]]]])])))) -/
def compiler_compile_main_v : v :=
  Closure (merge_env compiler_commonProg_env_44 init_env) (implode (lit "v33"))
    (Fun (implode (lit "v34"))
      (Let (some (implode (lit "v32")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "compiler_common_parse_target"))),
            Ident («namespace».Short (implode (lit "v33")))])
        (Let (some (implode (lit "v31")))
          (App Opapp
            [Ident
                («namespace».Long (implode (lit "compilerProg"))
                  («namespace».Short (implode (lit "compiler_parse_top_config")))),
              Ident («namespace».Short (implode (lit "v33")))])
          (Mat (Ident («namespace».Short (implode (lit "v32"))))
            [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v29"))],
                Mat (Ident («namespace».Short (implode (lit "v31"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v27"))],
                      Mat (Ident («namespace».Short (implode (lit "v27"))))
                        [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                            Mat (Ident («namespace».Short (implode (lit "v25"))))
                              [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                  Mat (Ident («namespace».Short (implode (lit "v23"))))
                                    [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                        Mat (Ident («namespace».Short (implode (lit "v21"))))
                                          [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                              Mat (Ident («namespace».Short (implode (lit "v19"))))
                                                [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v29"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v14")),
                                                                    Pvar (implode (lit "v13"))],
                                                                Let (some (implode (lit "v12")))
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "compiler_common_extend_conf"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v33")))],
                                                                      Ident («namespace».Short (implode (lit "v16")))])
                                                                  (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inl"))))
                                                                          [Pvar (implode (lit "v10"))],
                                                                        Let (some (implode (lit "v9")))
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "compilerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Recordtypeconfig")))))
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "compilerProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "infer_init_config")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v10"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v13"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v26"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v24"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v22"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v20"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v18")))])
                                                                          (Mat
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "compilerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "compiler_compile")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v9")))],
                                                                                    Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "basis_defProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "basis"))))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v34")))])
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v8")),
                                                                                    Pvar (implode (lit "v7"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_success"))))
                                                                                        [Pvar (implode (lit "v5"))],
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v5"))))
                                                                                        [(Pcon none
                                                                                              [Pvar
                                                                                                  (implode (lit "v4")),
                                                                                                Pvar
                                                                                                  (implode (lit "v3"))],
                                                                                            Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v3"))))
                                                                                              [(Pcon none
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v2")),
                                                                                                      Pvar
                                                                                                        (implode
                                                                                                          (lit "v1"))],
                                                                                                  Con none
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "compiler_common_add_tap_output"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v7")))],
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [App
                                                                                                                        Opapp
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v14"))),
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "backend_ffinames_to_string_list"))),
                                                                                                                                          App
                                                                                                                                            Opapp
                                                                                                                                            [App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "misc_the"))),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "[]"))))
                                                                                                                                                    []],
                                                                                                                                              App
                                                                                                                                                Opapp
                                                                                                                                                [Ident
                                                                                                                                                    («namespace».Long
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "from_labProg"))
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "lab_to_target_recordtypeconfigseldefffi_names")))),
                                                                                                                                                  App
                                                                                                                                                    Opapp
                                                                                                                                                    [Ident
                                                                                                                                                        («namespace».Long
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "from_labProg"))
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "backend_recordtypeconfigseldeflab_conf")))),
                                                                                                                                                      Ident
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "v1")))]]]]],
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v4")))],
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v2")))],
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "backend_recordtypeconfigseldefsymbols")))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1")))]],
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Long
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "from_labProg"))
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "backend_recordtypeconfigseldefexported")))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v1")))]],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v17")))],
                                                                                                              App
                                                                                                                (Test
                                                                                                                  (Compare
                                                                                                                    Lt)
                                                                                                                  IntT)
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0))]]],
                                                                                                      Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            []))])])]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_failure"))))
                                                                                        [Pvar (implode (lit "v6"))],
                                                                                      Con none
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "compiler_common_add_tap_output"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v7")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "List"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]],
                                                                                          App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "compilerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "compiler_error_to_str")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "v6")))]])])])),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inr"))))
                                                                          [Pvar (implode (lit "v11"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "List"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "compilerProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "compiler_error_to_str")))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "compilerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Configerror")))))
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "compiler_common_get_err_str"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "v12")))]]]])]))])])])])])])]),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v28"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "List"))))
                            [Con (some («namespace».Short (implode (lit "[]")))) []],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "compilerProg"))
                                  («namespace».Short (implode (lit "compiler_error_to_str")))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "compilerProg"))
                                    («namespace».Short (implode (lit "Configerror")))))
                                [App Strcat
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                              Ident («namespace».Short (implode (lit "v32")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                                  Ident («namespace».Short (implode (lit "v31")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])]),
              (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v30"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "List"))))
                      [Con (some («namespace».Short (implode (lit "[]")))) []],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "compilerProg"))
                            («namespace».Short (implode (lit "compiler_error_to_str")))),
                        Con
                          (some
                            («namespace».Long (implode (lit "compilerProg"))
                              («namespace».Short (implode (lit "Configerror")))))
                          [App Strcat
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                        Ident («namespace».Short (implode (lit "v32")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "compiler_common_get_err_str"))),
                                            Ident («namespace».Short (implode (lit "v31")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])]))))

/- HOL4: (∀x_1_x1_1_ v.
     COMPILER_COMPILE_ERROR_TYPE (ParseError x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Parseerror» 185 0)) [v4_1] ∧ STRING_TYPE x_1_x1_1_ v4_1) ∧
  (∀x_2_x2_1_ v.
     COMPILER_COMPILE_ERROR_TYPE (TypeError x_2_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Typeerror» 185 1)) [v3_1] ∧ STRING_TYPE x_2_x2_1_ v3_1) ∧
  (∀v. COMPILER_COMPILE_ERROR_TYPE AssembleError v ⇔ v = Conv (SOME (TypeStamp «Assembleerror» 185 2)) []) ∧
  ∀x_3_x4_1_ v.
    COMPILER_COMPILE_ERROR_TYPE (ConfigError x_3_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Configerror» 185 3)) [v1_1] ∧ STRING_TYPE x_3_x4_1_ v1_1 -/
def COMPILER_COMPILE_ERROR_TYPE : compile_error → semanticPrimitives.v → Prop
  | compile_error.ParseError x_1_x1_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Parseerror")) 185 0)) [v4_1] ∧ STRING_TYPE x_1_x1_1_ v4_1
  | compile_error.TypeError x_2_x2_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Typeerror")) 185 1)) [v3_1] ∧ STRING_TYPE x_2_x2_1_ v3_1
  | compile_error.AssembleError, v => v = Conv (some (TypeStamp (implode (lit "Assembleerror")) 185 2)) []
  | compile_error.ConfigError x_3_x4_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Configerror")) 185 3)) [v1_1] ∧ STRING_TYPE x_3_x4_1_ v1_1

/- HOL4: compiler_commonProg_env_45 = write «compiler_compile_main» compiler_compile_main_v compiler_commonProg_env_44 -/
def compiler_commonProg_env_45 : sem_env v :=
  write (implode (lit "compiler_compile_main")) compiler_compile_main_v compiler_commonProg_env_44

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def compiler_current_build_info_str_v : v := (HOL.Aux.specPick fun x => STRING_TYPE current_build_info_str x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env compiler_commonProg_env_45 init_env)
          (Lit
            (StrLit
              (implode
                (chars%
                  "The CakeML compiler\n\nVersion details:\nWed Dec 16 06:31:47 2026 UTC\n\nCakeML: 080a3bdd0ff444663865436b59819714452f969d\nHOL4:   5da890e716bb47caff1dd1adb23f074a83dd9ec2\nPolyML: Poly/ML 5.9.2 Release    RTS version: X86_64-5.9.2 (Git version v5.9.2)\n"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Lit
              (StrLit
                (implode
                  (lit
                    "The CakeML compiler\n\nVersion details:\nWed Dec 16 06:31:47 2026 UTC\n\nCakeML: 080a3bdd0ff444663865436b59819714452f969d\nHOL4:   5da890e716bb47caff1dd1adb23f074a83dd9ec2\nPolyML: Poly/ML 5.9.2 Release    RTS version: X86_64-5.9.2 (Git version v5.9.2)\n")))) →
          refs' = [])).val

/- HOL4: compiler_commonProg_env_46 =
  write «compiler_current_build_info_str» compiler_current_build_info_str_v compiler_commonProg_env_45 -/
def compiler_commonProg_env_46 : sem_env v :=
  write (implode (lit "compiler_current_build_info_str")) compiler_current_build_info_str_v compiler_commonProg_env_45

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
-- `chars%` (module CharList) is the text as HOL4's list of characters, which Lean compares quickly.
def compiler_help_string_v : v := (HOL.Aux.specPick fun x => STRING_TYPE help_string x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env compiler_commonProg_env_46 init_env)
          (Lit
            (StrLit
              (implode
                (chars%
                  "\nUsage:  cake [OPTIONS] < input_file > output_file\n\nThe cake executable is usually invoked as shown above. The different\nOPTIONS are described in the OPTIONS listing below.\n\nOne can also run the cake execuable as follows to print a listing of\nthe type of each top-level binding (including the bindings made in\nthe standard basis library).\n\nUsage:  cake --types < input_file\n\nOne can invoke the cake executable to print this help message (--help)\nor version information (--version) without an input_file:\n\nUsage:  cake --version\nUsage:  cake --help\n\nOPTIONS:\n\n  --repl        starts an interactive read-eval-print loop; all other\n                flags are ignored, when the --repl flag is present\n\n  --reg_alg=N   N is a natural number that specifies the register\n                allocation algorithm to use:\n                   0   - simple allocator, no spill heuristics\n                   1   - simple allocator, spill heuristics\n                   2   - IRC allocator, no spill heuristics (default)\n                   3   - IRC allocator, spill heuristics\n                   >=4 - linear scan allocator\n\n  --gc=G        specifies garbage collector type; here G is one of:\n                   none   - no garbage collector is used\n                   simple - a non-generational Cheney (default)\n                   genN   - a generational Cheney garbage collector is\n                            used; the size of the nursery generation is\n                            N machine words (example: --gc=gen5000)\n\n  --target=T    specifies that compilation should produce code for target\n                T, where T can be one of x64, arm8, mips, riscv, arm7\n                and ag32. The default is x64.\n\n  --sexp=B      B can be either true or false; here false means that the\n                input will be parsed as normal CakeML concrete syntax;\n                true means that the input is parsed as an s-expression.\n\n  --print_sexp  causes the cake to print the given program in\n                s-expression format; with this option, the compiler\n                does not generate machine code.\n\n  --exclude_prelude=B   here B can be either true or false; the default\n                is false; setting this to true causes the compiler not\n                to include the standard basis library.\n\n  --skip_type_inference=B   here B can be either true or false; the\n                default is false; true will make the compiler skip\n                type inference. There are no gurantees of safety if\n                the type inferencer is skipped.\n\n  --explore     outputs intermediate forms of the compiled program\n\n  --main_return=B   here B can be either true or false; the default is\n                false; setting this to true causes the main function to\n                return to caller instead of exit; this option is\n                required to use multiple entry points.\n\nADDITIONAL OPTIONS:\n\nOptimisations can be configured using the following advanced options.\n\n  --jump=B    true means conditional jumps to be used for out-of-stack checks\n  --multi=B   true means clos_to_bvl phase is to use multi optimisation\n  --known=B   true means clos_to_bvl phase is to use known optimisation\n  --call=B    true means clos_to_bvl phase is to use call optimisation\n  --tmc=B     true means tail-call modulo cons optimisations is used\n  --tailrec=B true means attempts to turn functions into tail-rec form\n  --inline_factor=N  threshold used by for ClosLang inliner in known pass\n  --max_body_size=N  threshold used by for ClosLang inliner in known pass\n  --max_app=N   max number of optimised curried applications in multi pass (1 to 1000)\n  --inline_size=N  threshold used by for BVL inliner pass\n  --exp_cut=N  threshold for when to cut large expression into subfunctions\n  --split=B  true means main expression will be split at sequencing (;)\n  --tag_bits=N  number of tag bits in every pointer\n  --len_bits=N  number of length bits in every pointer\n  --pad_bits=N  number of zero padding in every pointer\n  --len_size=N  size of length field in heap object header cells\n  --emit_empty_ffi=B  true emits debugging FFI calls for use with DEBUG_FFI\n  --hash_size=N  size of the memoization table used by instruction encoder\n  --perf_callgraph=B  unverified: emit C-stack shadowing so `perf record\n                --call-graph fp` produces correct call graphs (x64 only)\n\n"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Lit
              (StrLit
                (implode
                  (lit
                    "\nUsage:  cake [OPTIONS] < input_file > output_file\n\nThe cake executable is usually invoked as shown above. The different\nOPTIONS are described in the OPTIONS listing below.\n\nOne can also run the cake execuable as follows to print a listing of\nthe type of each top-level binding (including the bindings made in\nthe standard basis library).\n\nUsage:  cake --types < input_file\n\nOne can invoke the cake executable to print this help message (--help)\nor version information (--version) without an input_file:\n\nUsage:  cake --version\nUsage:  cake --help\n\nOPTIONS:\n\n  --repl        starts an interactive read-eval-print loop; all other\n                flags are ignored, when the --repl flag is present\n\n  --reg_alg=N   N is a natural number that specifies the register\n                allocation algorithm to use:\n                   0   - simple allocator, no spill heuristics\n                   1   - simple allocator, spill heuristics\n                   2   - IRC allocator, no spill heuristics (default)\n                   3   - IRC allocator, spill heuristics\n                   >=4 - linear scan allocator\n\n  --gc=G        specifies garbage collector type; here G is one of:\n                   none   - no garbage collector is used\n                   simple - a non-generational Cheney (default)\n                   genN   - a generational Cheney garbage collector is\n                            used; the size of the nursery generation is\n                            N machine words (example: --gc=gen5000)\n\n  --target=T    specifies that compilation should produce code for target\n                T, where T can be one of x64, arm8, mips, riscv, arm7\n                and ag32. The default is x64.\n\n  --sexp=B      B can be either true or false; here false means that the\n                input will be parsed as normal CakeML concrete syntax;\n                true means that the input is parsed as an s-expression.\n\n  --print_sexp  causes the cake to print the given program in\n                s-expression format; with this option, the compiler\n                does not generate machine code.\n\n  --exclude_prelude=B   here B can be either true or false; the default\n                is false; setting this to true causes the compiler not\n                to include the standard basis library.\n\n  --skip_type_inference=B   here B can be either true or false; the\n                default is false; true will make the compiler skip\n                type inference. There are no gurantees of safety if\n                the type inferencer is skipped.\n\n  --explore     outputs intermediate forms of the compiled program\n\n  --main_return=B   here B can be either true or false; the default is\n                false; setting this to true causes the main function to\n                return to caller instead of exit; this option is\n                required to use multiple entry points.\n\nADDITIONAL OPTIONS:\n\nOptimisations can be configured using the following advanced options.\n\n  --jump=B    true means conditional jumps to be used for out-of-stack checks\n  --multi=B   true means clos_to_bvl phase is to use multi optimisation\n  --known=B   true means clos_to_bvl phase is to use known optimisation\n  --call=B    true means clos_to_bvl phase is to use call optimisation\n  --tmc=B     true means tail-call modulo cons optimisations is used\n  --tailrec=B true means attempts to turn functions into tail-rec form\n  --inline_factor=N  threshold used by for ClosLang inliner in known pass\n  --max_body_size=N  threshold used by for ClosLang inliner in known pass\n  --max_app=N   max number of optimised curried applications in multi pass (1 to 1000)\n  --inline_size=N  threshold used by for BVL inliner pass\n  --exp_cut=N  threshold for when to cut large expression into subfunctions\n  --split=B  true means main expression will be split at sequencing (;)\n  --tag_bits=N  number of tag bits in every pointer\n  --len_bits=N  number of length bits in every pointer\n  --pad_bits=N  number of zero padding in every pointer\n  --len_size=N  size of length field in heap object header cells\n  --emit_empty_ffi=B  true emits debugging FFI calls for use with DEBUG_FFI\n  --hash_size=N  size of the memoization table used by instruction encoder\n  --perf_callgraph=B  unverified: emit C-stack shadowing so `perf record\n                --call-graph fp` produces correct call graphs (x64 only)\n\n")))) →
          refs' = [])).val

/- HOL4: compiler_commonProg_env_47 = write «compiler_help_string» compiler_help_string_v compiler_commonProg_env_46 -/
def compiler_commonProg_env_47 : sem_env v :=
  write (implode (lit "compiler_help_string")) compiler_help_string_v compiler_commonProg_env_46

/- HOL4: compiler_commonprog_nonzero_exit_code_for_error_msg_v =
  Closure (merge_env compiler_commonProg_env_47 init_env) «v2»
    (If (App Opapp [Var (Short «compiler_common_is_error_msg»); Var (Short «v2»)])
       (Let (SOME «v1») (App (FFI «») [Lit (StrLit «nonzero_exit»); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
          (Let (SOME «a») (Con NONE [])
             (Let (SOME «n») (Lit (IntLit 18446744073709551616))
                (Let NONE (App Aalloc [Var (Short «n»); Var (Short «n»)]) (Var (Short «a»)))))) (Con NONE [])) -/
def compiler_commonprog_nonzero_exit_code_for_error_msg_v : v :=
  Closure (merge_env compiler_commonProg_env_47 init_env) (implode (lit "v2"))
    (If
      (App Opapp
        [Ident («namespace».Short (implode (lit "compiler_common_is_error_msg"))),
          Ident («namespace».Short (implode (lit "v2")))])
      (Let (some (implode (lit "v1")))
        (App (FFI (implode []))
          [Lit (StrLit (implode (lit "nonzero_exit"))),
            App Aw8alloc [Lit (IntLit (int_of_num 0)), Lit (Word8 (n2w 0))]])
        (Let (some (implode (lit "a"))) (Con none [])
          (Let (some (implode (lit "n"))) (Lit (IntLit (int_of_num 18446744073709551616)))
            (Let none
              (App Aalloc
                [Ident («namespace».Short (implode (lit "n"))), Ident («namespace».Short (implode (lit "n")))])
              (Ident («namespace».Short (implode (lit "a"))))))))
      (Con none []))

end compiler_commonProg
