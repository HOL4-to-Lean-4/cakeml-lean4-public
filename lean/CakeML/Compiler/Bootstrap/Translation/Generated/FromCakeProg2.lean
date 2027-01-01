import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg1
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_cakeProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE LIT_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident Implode IntLit IntT Leq Let ListAppend Log Lt Mat Opapp Orelse Pcon Pvar StrLit StrT Strcat Strlen Strsub Test arith dec lop op opb prim_type test)
open backend_common (bind_tag orphan_trace tra)
open explorerProg (BACKEND_COMMON_TRA_TYPE FLATLANG_EXP_TYPE)
open flatLang (bool_id)
open from_flatProg (from_flatProg_env_54)
open from_labProg (NAMESPACE_NAMESPACE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (fast_compare implode mlstring)
open pattern_common (EmptyPos Pos position)
open pattern_exh (RefC TagC TupC ctor)
open pattern_semantics (Any Conj Cons Disj Fail Leaf LitEq PosTest Ref TagLenEq TypeFail dGuard dTest dTree)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)
open source_dce (Names empty_names long_names)
open source_eval_init (eval_body eval_fail init_body prelude)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues lift_mode lift_tree str_empty)
open source_to_flat (alloc_env_ref environment environment_generation_store om_tra str_sep)
open std_prelude (OPTION_TYPE)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
/- HOL4: <pretty text omitted: 116421 term nodes> -/
def source_to_flat_compile_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_50 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_decs"), implode (lit "v123"),
        Fun (implode (lit "v124"))
          (Fun (implode (lit "v125"))
            (Fun (implode (lit "v126"))
              (Fun (implode (lit "v127"))
                (Fun (implode (lit "v128"))
                  (Mat (Ident («namespace».Short (implode (lit "v128"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Ident («namespace».Short (implode (lit "v124"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v125"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "source_to_flat_empty_env"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v127"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                        Mat (Ident («namespace».Short (implode (lit "v121"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Mat (Ident («namespace».Short (implode (lit "v122"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dlet")))))
                                      [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                                        Pvar (implode (lit "v35"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_simple_dlet"))),
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v35")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Let (some (implode (lit "v25")))
                                            (App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v124"))),
                                                ast.Lit (IntLit (int_of_num 4))])
                                            (Let (some (implode (lit "v24")))
                                              (App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "rev")))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                      Ident («namespace».Short (implode (lit "v36")))]])
                                              (Let (some (implode (lit "v23")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_to_flat_compile_exp"))),
                                                            App ListAppend
                                                              [Ident («namespace».Short (implode (lit "v24"))),
                                                                Ident («namespace».Short (implode (lit "v123")))]],
                                                        Ident («namespace».Short (implode (lit "v126")))],
                                                    Ident («namespace».Short (implode (lit "v35")))])
                                                (Let (some (implode (lit "v22")))
                                                  (App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "length")))),
                                                      Ident («namespace».Short (implode (lit "v24")))])
                                                  (Let (some (implode (lit "v21")))
                                                    (App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v25"))),
                                                        Ident («namespace».Short (implode (lit "v22")))])
                                                    (Con none
                                                      [Ident («namespace».Short (implode (lit "v21"))),
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "source_to_flat_recordtypenext_indicesseldefvidx_fupd")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "const"))),
                                                                        App (Arith ast.Add IntT)
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v125")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v22")))]]],
                                                                Ident («namespace».Short (implode (lit "v125")))],
                                                            Con none
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "Recordtypeenvironment")))))
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "namespace_nsempty"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "namespace_alist_to_ns"))),
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v36"))))
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pany")))))
                                                                                [],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pvar")))))
                                                                                [Pvar (implode (lit "v12"))],
                                                                              Mat
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_alloc_defs"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v25")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v125")))]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v24")))])
                                                                                [(Pcon
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      [],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []),
                                                                                  (Pcon
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Pvar (implode (lit "v11")),
                                                                                        Pvar (implode (lit "v10"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v11"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v9")),
                                                                                              Pvar
                                                                                                (implode (lit "v8"))],
                                                                                          Mat
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v8"))))
                                                                                            [(Pcon
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "from_labProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Glob")))))
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v5")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v4")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v3"))],
                                                                                                Mat
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v10"))))
                                                                                                  [(Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        [],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con none
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v9"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Glob")))))
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v5"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v4"))),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "source_to_flat_exp_info"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v35")))]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]),
                                                                                                    (Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2")),
                                                                                                          Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v1"))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con none
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v9"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Glob")))))
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v5"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v4"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v3")))]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v2"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1")))]])]),
                                                                                              (Pcon
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "from_labProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Local")))))
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v7")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v6"))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Con none
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v9"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "from_labProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Local")))))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v7"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v6")))]],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v10")))])])])]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Plit")))))
                                                                                [Pvar (implode (lit "v13"))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pcon")))))
                                                                                [Pvar (implode (lit "v15")),
                                                                                  Pvar (implode (lit "v14"))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pref")))))
                                                                                [Pvar (implode (lit "v16"))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Pas")))))
                                                                                [Pvar (implode (lit "v18")),
                                                                                  Pvar (implode (lit "v17"))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Ptannot")))))
                                                                                [Pvar (implode (lit "v20")),
                                                                                  Pvar (implode (lit "v19"))],
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_to_flat_alloc_defs"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v25")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v125")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24")))])]]],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Mat")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "None_1")))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v23"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con none
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "source_to_flat_compile_pat"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v126")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v36")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "source_to_flat_make_varls"))),
                                                                                                    ast.Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          0))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "explorerProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "None_1")))))
                                                                                                  []],
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_labProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v125")))]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v24")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]])))))),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v34"))],
                                          Mat (Ident («namespace».Short (implode (lit "v34"))))
                                            [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                                Mat
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "source_to_flat_recordtypeenvironmentseldefv")))),
                                                              Ident («namespace».Short (implode (lit "v126")))]],
                                                      Ident («namespace».Short (implode (lit "v32")))])
                                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v124"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v125"))),
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Recordtypeenvironment")))))
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "namespace_nsempty"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "namespace_nsempty")))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v127"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]),
                                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                        [Pvar (implode (lit "v31"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                        [(Pcon
                                                              (some
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "Glob")))))
                                                              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                                                                Pvar (implode (lit "v26"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v124"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v125"))),
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "Recordtypeenvironment")))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "namespace_nsempty"))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "namespace_alist_to_ns"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con none
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v33"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Glob")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v28"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v27"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v26")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v127"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]),
                                                          (Pcon
                                                              (some
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "Local")))))
                                                              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v124"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v125"))),
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "Recordtypeenvironment")))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "namespace_nsempty"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "namespace_nsempty")))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v127"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]])])])])]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dletrec")))))
                                      [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                    Let (some (implode (lit "v43")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "fst")))],
                                          Ident («namespace».Short (implode (lit "v44")))])
                                      (Let (some (implode (lit "v41")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "namespace_nsbindlist"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Fun (implode (lit "v42"))
                                                          (Con none
                                                            [Ident («namespace».Short (implode (lit "v42"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short (implode (lit "Local")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "None_1")))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v42")))]])],
                                                    Ident («namespace».Short (implode (lit "v43")))]],
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                Ident («namespace».Short (implode (lit "v126")))]])
                                        (Let (some (implode (lit "v40")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_to_flat_compile_funs"))),
                                                      Ident («namespace».Short (implode (lit "v123")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              Ident («namespace».Short (implode (lit "v41")))]],
                                                      Ident («namespace».Short (implode (lit "v126")))]],
                                              Ident («namespace».Short (implode (lit "v44")))])
                                          (Let (some (implode (lit "v39")))
                                            (App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v124"))),
                                                ast.Lit (IntLit (int_of_num 1))])
                                            (Let (some (implode (lit "v38")))
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "Recordtypeenvironment")))))
                                                [Ident («namespace».Short (implode (lit "namespace_nsempty"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "namespace_alist_to_ns"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_to_flat_alloc_defs"))),
                                                                  Ident («namespace».Short (implode (lit "v39")))],
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                  Ident («namespace».Short (implode (lit "v125")))]],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "rev")))),
                                                              Ident («namespace».Short (implode (lit "v43")))]]]])
                                              (Con none
                                                [App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v39"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v44")))]],
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "source_to_flat_recordtypenext_indicesseldefvidx_fupd")))),
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "const"))),
                                                                  App (Arith ast.Add IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v125")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v44")))]]]],
                                                          Ident («namespace».Short (implode (lit "v125")))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v38"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v127"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Letrec")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_to_flat_join_all_names"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v123")))],
                                                                      Ident («namespace».Short (implode (lit "v40"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "source_to_flat_make_varls"))),
                                                                                      ast.Lit (IntLit (int_of_num 0))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "None_1")))))
                                                                                    []],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v125")))]],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "rev")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v43")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]])))))),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dtype")))))
                                      [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                    Let (some (implode (lit "v50")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "mapi")))),
                                              Fun (implode (lit "v56"))
                                                (Fun (implode (lit "v55"))
                                                  (Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v53"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v52")),
                                                                  Pvar (implode (lit "v51"))],
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "source_to_flat_alloc_tags"))),
                                                                      App (Arith ast.Add IntT)
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_to_flat_recordtypenext_indicesseldeftidx")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v125")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v56")))]],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v51")))])])]))],
                                          Ident («namespace».Short (implode (lit "v57")))])
                                      (Con none
                                        [Ident («namespace».Short (implode (lit "v124"))),
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "source_to_flat_recordtypenext_indicesseldeftidx_fupd")))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          App (Arith ast.Add IntT)
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "source_to_flat_recordtypenext_indicesseldeftidx")))),
                                                                  Ident («namespace».Short (implode (lit "v125")))],
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "length")))),
                                                                  Ident («namespace».Short (implode (lit "v57")))]]]],
                                                  Ident («namespace».Short (implode (lit "v125")))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Recordtypeenvironment")))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "foldl_1"))),
                                                                  Fun (implode (lit "v49"))
                                                                    (Fun (implode (lit "v48"))
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v48"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v47")),
                                                                                Pvar (implode (lit "v46"))],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "namespace_nsappend"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v47")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v49")))])]))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "namespace_nsempty")))],
                                                          Ident («namespace».Short (implode (lit "v50")))],
                                                      Ident («namespace».Short (implode (lit "namespace_nsempty")))],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v127"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dtabbrev")))))
                                      [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")),
                                        Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v124"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v125"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "source_to_flat_empty_env"))),
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dexn")))))
                                      [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")),
                                        Pvar (implode (lit "v63"))],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v124"))),
                                        Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit
                                                              "source_to_flat_recordtypenext_indicesseldefeidx_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypenext_indicesseldefeidx")))),
                                                                Ident («namespace».Short (implode (lit "v125")))],
                                                            ast.Lit (IntLit (int_of_num 1))]]],
                                                Ident («namespace».Short (implode (lit "v125")))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Recordtypeenvironment")))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nssing"))),
                                                            Ident («namespace».Short (implode (lit "v64")))],
                                                        Con none
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypenext_indicesseldefeidx")))),
                                                                Ident («namespace».Short (implode (lit "v125")))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]],
                                                    Ident («namespace».Short (implode (lit "namespace_nsempty")))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dmod")))))
                                      [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                    Let (some (implode (lit "v74")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_to_flat_compile_decs"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v76"))),
                                                                  Ident («namespace».Short (implode (lit "v123")))]],
                                                          Ident («namespace».Short (implode (lit "v124")))],
                                                      Ident («namespace».Short (implode (lit "v125")))],
                                                  Ident («namespace».Short (implode (lit "v126")))],
                                              Ident («namespace».Short (implode (lit "v127")))],
                                          Ident («namespace».Short (implode (lit "v75")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v74"))))
                                        [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                                            Mat (Ident («namespace».Short (implode (lit "v72"))))
                                              [(Pcon none [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v70"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v68"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v67")),
                                                                  Pvar (implode (lit "v66"))],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v73"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v71"))),
                                                                      Con none
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_to_flat_lift_env"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v76")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v69")))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v67"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v66")))]]]])])])])])),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dlocal")))))
                                      [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                    Let (some (implode (lit "v94")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_to_flat_compile_decs"))),
                                                              Ident («namespace».Short (implode (lit "v123")))],
                                                          Ident («namespace».Short (implode (lit "v124")))],
                                                      Ident («namespace».Short (implode (lit "v125")))],
                                                  Ident («namespace».Short (implode (lit "v126")))],
                                              Ident («namespace».Short (implode (lit "v127")))],
                                          Ident («namespace».Short (implode (lit "v96")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v94"))))
                                        [(Pcon none [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                                            Mat (Ident («namespace».Short (implode (lit "v92"))))
                                              [(Pcon none [Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v88"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v87")),
                                                                  Pvar (implode (lit "v86"))],
                                                              Let (some (implode (lit "v85")))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_to_flat_compile_decs"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v123")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v93")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v91")))],
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_to_flat_extend_env"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v89")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v126")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v87")))],
                                                                    Ident («namespace».Short (implode (lit "v95")))])
                                                                (Mat (Ident («namespace».Short (implode (lit "v85"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v84")),
                                                                          Pvar (implode (lit "v83"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v83"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v82")),
                                                                                Pvar (implode (lit "v81"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v81"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v80")),
                                                                                      Pvar (implode (lit "v79"))],
                                                                                  Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v79"))))
                                                                                    [(Pcon none
                                                                                          [Pvar (implode (lit "v78")),
                                                                                            Pvar (implode (lit "v77"))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v84"))),
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v82"))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v80"))),
                                                                                                    Con none
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v78"))),
                                                                                                        App ListAppend
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v86"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v77")))]]]]])])])])]))])])])])),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Denv")))))
                                      [Pvar (implode (lit "v97"))],
                                    Con none
                                      [App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v124"))),
                                            ast.Lit (IntLit (int_of_num 1))],
                                        Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit
                                                              "source_to_flat_recordtypenext_indicesseldefvidx_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                Ident («namespace».Short (implode (lit "v125")))],
                                                            ast.Lit (IntLit (int_of_num 1))]]],
                                                Ident («namespace».Short (implode (lit "v125")))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Recordtypeenvironment")))))
                                                  [Ident («namespace».Short (implode (lit "namespace_nsempty"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nsbind"))),
                                                                Ident («namespace».Short (implode (lit "v97")))],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "Glob")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "None_1")))))
                                                                  [],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short (implode (lit "Noinfo")))))
                                                                  []]],
                                                        Ident («namespace».Short (implode (lit "namespace_nsempty")))]],
                                                Con none
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd"))),
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "const"))),
                                                                App (Arith ast.Add IntT)
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v127")))],
                                                                    ast.Lit (IntLit (int_of_num 1))]]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd"))),
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "const"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "sptree_insert_1"))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v127")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v126")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "source_to_flat_recordtypeenvironment_generation_storeseldefenvs"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v127")))]]]],
                                                            Ident («namespace».Short (implode (lit "v127")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Globalvarinit")))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "source_to_flat_recordtypenext_indicesseldefvidx")))),
                                                                    Ident («namespace».Short (implode (lit "v125")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_to_flat_env_id_tuple"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "source_to_flat_recordtypeenvironment_generation_storeseldefgeneration"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v127")))]],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v127")))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dopen")))))
                                      [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "source_to_flat_open_compile_env"))),
                                              Ident («namespace».Short (implode (lit "v99")))],
                                          Ident («namespace».Short (implode (lit "v126")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v124"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v125"))),
                                                  Con none
                                                    [Ident
                                                        («namespace».Short (implode (lit "source_to_flat_empty_env"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v127"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v98"))],
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v124"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v125"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v98"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v127"))),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]]])])]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v120")), Pvar (implode (lit "v119"))],
                              Let (some (implode (lit "v118")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_compile_decs"))),
                                                        Ident («namespace».Short (implode (lit "v123")))],
                                                    Ident («namespace».Short (implode (lit "v124")))],
                                                Ident («namespace».Short (implode (lit "v125")))],
                                            Ident («namespace».Short (implode (lit "v126")))],
                                        Ident («namespace».Short (implode (lit "v127")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v122"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v118"))))
                                  [(Pcon none [Pvar (implode (lit "v117")), Pvar (implode (lit "v116"))],
                                      Mat (Ident («namespace».Short (implode (lit "v116"))))
                                        [(Pcon none [Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                                            Mat (Ident («namespace».Short (implode (lit "v114"))))
                                              [(Pcon none [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v112"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                                                        Let (some (implode (lit "v109")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_to_flat_compile_decs"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v123")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v117")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v115")))],
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "source_to_flat_extend_env"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v113")))],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v126")))]],
                                                                  Ident («namespace».Short (implode (lit "v111")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v120"))),
                                                                  Ident («namespace».Short (implode (lit "v119")))]])
                                                          (Mat (Ident («namespace».Short (implode (lit "v109"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v108")),
                                                                    Pvar (implode (lit "v107"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v107"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v106")),
                                                                          Pvar (implode (lit "v105"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v105"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v104")),
                                                                                Pvar (implode (lit "v103"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v103"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v102")),
                                                                                      Pvar (implode (lit "v101"))],
                                                                                  Con none
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v108"))),
                                                                                      Con none
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v106"))),
                                                                                          Con none
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "source_to_flat_extend_env"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v104")))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v113")))],
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v102"))),
                                                                                                  App ListAppend
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v110"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v101")))]]]]])])])])]))])])])]))])]))))))]
    (implode (lit "source_to_flat_compile_decs"))

/- HOL4: from_cakeProg_env_51 = write «source_to_flat_compile_decs» source_to_flat_compile_decs_v from_cakeProg_env_50 -/
def from_cakeProg_env_51 : sem_env v :=
  write (implode (lit "source_to_flat_compile_decs")) source_to_flat_compile_decs_v from_cakeProg_env_50

/- HOL4: source_to_flat_compile_prog_v =
  Closure (merge_env from_cakeProg_env_51 (merge_env from_flatProg_env_54 init_env)) «v13»
    (Fun «v14»
       (Let (SOME «v12»)
          (App Opapp
             [App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypenext_indicesseldefvidx_fupd»));
                 App Opapp
                   [Var (Short «const»);
                    App (Arith Add IntT)
                      [App Opapp
                         [Var (Long «from_labProg» (Short «source_to_flat_recordtypenext_indicesseldefvidx»));
                          App Opapp
                            [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefnext»));
                             Var (Short «v13»)]]; Lit (IntLit 1)]]];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefnext»)); Var (Short «v13»)]])
          (Let (SOME «v11»)
             (Con (SOME (Short «Recordtypeenvironment_generation_store»))
                [Lit (IntLit 0);
                 App Opapp
                   [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironment_storeseldefnext»));
                    App Opapp
                      [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefenvs»)); Var (Short «v13»)]];
                 Con (SOME (Short «Ln»)) []])
             (Let (SOME «v10»)
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_to_flat_compile_decs»); Con (SOME (Short «[]»)) []];
                                Lit (IntLit 1)]; Var (Short «v12»)];
                          App Opapp
                            [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefmod_env»));
                             Var (Short «v13»)]]; Var (Short «v11»)]; Var (Short «v14»)])
                (Mat (Var (Short «v10»))
                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v8»))
                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                         Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Mat (Var (Short «v4»))
                               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                 Let (SOME «v1»)
                                   (Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment_store»)))
                                      [App (Arith Add IntT)
                                         [App Opapp
                                            [Var
                                               (Long «from_labProg»
                                                  (Short «source_to_flat_recordtypeenvironment_storeseldefnext»));
                                             App Opapp
                                               [Var
                                                  (Long «from_labProg»
                                                     (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                Var (Short «v13»)]]; Lit (IntLit 1)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «sptree_insert_1»);
                                                App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «source_to_flat_recordtypeenvironment_storeseldefnext»));
                                                   App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                      Var (Short «v13»)]]];
                                             App Opapp
                                               [Var
                                                  (Short
                                                     «source_to_flat_recordtypeenvironment_generation_storeseldefenvs»);
                                                Var (Short «v3»)]];
                                          App Opapp
                                            [Var
                                               (Long «from_labProg»
                                                  (Short «source_to_flat_recordtypeenvironment_storeseldefenv_gens»));
                                             App Opapp
                                               [Var
                                                  (Long «from_labProg»
                                                     (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                Var (Short «v13»)]]]])
                                   (Con NONE
                                      [App Opapp
                                         [App Opapp
                                            [Var
                                               (Long «from_labProg»
                                                  (Short «source_to_flat_recordtypeconfigseldefnext_fupd»));
                                             App Opapp [Var (Short «const»); Var (Short «v7»)]];
                                          App Opapp
                                            [App Opapp
                                               [Var
                                                  (Long «from_labProg»
                                                     (Short «source_to_flat_recordtypeconfigseldefmod_env_fupd»));
                                                App Opapp [Var (Short «const»); Var (Short «v5»)]];
                                             App Opapp
                                               [App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «source_to_flat_recordtypeconfigseldefenvs_fupd»));
                                                   App Opapp [Var (Short «const»); Var (Short «v1»)]];
                                                Var (Short «v13»)]]];
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «source_to_flat_glob_alloc»); Var (Short «v7»)];
                                             Var (Short «v13»)];
                                          Con (SOME (Short «::»))
                                            [Var (Short «source_to_flat_alloc_env_ref»); Var (Short «v2»)]]]))])])])]))))) -/
def source_to_flat_compile_prog_v : v :=
  Closure (merge_env from_cakeProg_env_51 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Let (some (implode (lit "v12")))
        (App Opapp
          [App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx_fupd")))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "const"))),
                    App (Arith ast.Add IntT)
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx")))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefnext")))),
                                Ident («namespace».Short (implode (lit "v13")))]],
                        ast.Lit (IntLit (int_of_num 1))]]],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefnext")))),
                Ident («namespace».Short (implode (lit "v13")))]])
        (Let (some (implode (lit "v11")))
          (Con (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
            [ast.Lit (IntLit (int_of_num 0)),
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                      Ident («namespace».Short (implode (lit "v13")))]],
              Con (some («namespace».Short (implode (lit "Ln")))) []])
          (Let (some (implode (lit "v10")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_compile_decs"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                ast.Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v12")))],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefmod_env")))),
                            Ident («namespace».Short (implode (lit "v13")))]],
                    Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v14")))])
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    Let (some (implode (lit "v1")))
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "Recordtypeenvironment_store")))))
                                        [App (Arith ast.Add IntT)
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit
                                                            "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              ast.Lit (IntLit (int_of_num 1))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "source_to_flat_recordtypeconfigseldefenvs")))),
                                                              Ident («namespace».Short (implode (lit "v13")))]]],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit
                                                              "source_to_flat_recordtypeenvironment_generation_storeseldefenvs"))),
                                                      Ident («namespace».Short (implode (lit "v3")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit
                                                            "source_to_flat_recordtypeenvironment_storeseldefenv_gens")))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                                                      Ident («namespace».Short (implode (lit "v13")))]]]])
                                      (Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "source_to_flat_recordtypeconfigseldefnext_fupd")))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "const"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "source_to_flat_recordtypeconfigseldefmod_env_fupd")))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          Ident («namespace».Short (implode (lit "v5")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeconfigseldefenvs_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              Ident («namespace».Short (implode (lit "v1")))]],
                                                      Ident («namespace».Short (implode (lit "v13")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "source_to_flat_glob_alloc"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident
                                                    («namespace».Short (implode (lit "source_to_flat_alloc_env_ref"))),
                                                  Ident («namespace».Short (implode (lit "v2")))]]]))])])])])))))

/- HOL4: from_cakeProg_env_52 = write «source_to_flat_compile_prog» source_to_flat_compile_prog_v from_cakeProg_env_51 -/
def from_cakeProg_env_52 : sem_env v :=
  write (implode (lit "source_to_flat_compile_prog")) source_to_flat_compile_prog_v from_cakeProg_env_51

/- HOL4: ast_every_exp_v =
  Recclosure (merge_env from_cakeProg_env_52 (merge_env from_flatProg_env_54 init_env))
    [(«ast_every_exp»,«v46»,
      Fun «v47»
        (Mat (Var (Short «v47»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
             Log Andalso (App Opapp [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v1»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v1»)]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v6»; Pvar «v5»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Handle»))) [Var (Short «v6»); Var (Short «v5»)]])
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v6»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v4»
                        (Mat (Var (Short «v4»))
                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                             App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v2»)])])];
                   Var (Short «v5»)]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v7»],
             App Opapp [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v7»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v10»; Pvar «v9»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v10»); Var (Short «v9»)]])
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v8»
                        (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v8»)])];
                   Var (Short «v9»)]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v11»],
             App Opapp [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v11»)]]);
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v13»; Pvar «v12»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v13»); Var (Short «v12»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v12»)]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v16»; Pvar «v15»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v16»); Var (Short «v15»)]])
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v14»
                        (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v14»)])];
                   Var (Short «v15»)]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v46»);
                      Con (SOME (Long «Ast» (Short «Log»))) [Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]])
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v18»)]))
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v17»)]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
             Log Andalso
               (Log Andalso
                  (Log Andalso
                     (App Opapp
                        [Var (Short «v46»);
                         Con (SOME (Long «Ast» (Short «If»))) [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»)]])
                     (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v22»)]))
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v21»)]))
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v20»)]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v27»; Pvar «v26»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v27»); Var (Short «v26»)]])
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v27»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v25»
                        (Mat (Var (Short «v25»))
                           [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                             App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v23»)])])];
                   Var (Short «v26»)]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v46»);
                      Con (SOME (Long «Ast» (Short «Let»))) [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»)]])
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v29»)]))
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v28»)]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v37»; Pvar «v36»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v46»);
                      Con (SOME (Long «Ast» (Short «Letrec»))) [Var (Short «v37»); Var (Short «v36»)]])
                  (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v36»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v35»
                        (Mat (Var (Short «v35»))
                           [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                             Mat (Var (Short «v33»))
                               [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                 App Opapp
                                   [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v31»)])])])];
                   Var (Short «v37»)]));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v39»; Pvar «v38»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Tannot»))) [Var (Short «v39»); Var (Short «v38»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v39»)]));
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v41»; Pvar «v40»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Lannot»))) [Var (Short «v41»); Var (Short «v40»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v41»)]));
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v43»; Pvar «v42»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v43»); Var (Short «v42»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v42»)]));
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v45»; Pvar «v44»],
             Log Andalso
               (App Opapp
                  [Var (Short «v46»); Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v45»); Var (Short «v44»)]])
               (App Opapp [App Opapp [Var (Short «ast_every_exp»); Var (Short «v46»)]; Var (Short «v45»)]))]))]
    «ast_every_exp» -/
def ast_every_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_52 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "ast_every_exp"), implode (lit "v46"),
        Fun (implode (lit "v47"))
          (Mat (Ident («namespace».Short (implode (lit "v47"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                        [Ident («namespace».Short (implode (lit "v1")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v46"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v5")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v6")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v4"))
                            (Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                                          Ident («namespace».Short (implode (lit "v46")))],
                                      Ident («namespace».Short (implode (lit "v2")))])])],
                      Ident («namespace».Short (implode (lit "v5")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v7"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v46"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Ident («namespace».Short (implode (lit "v7")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Ident («namespace».Short (implode (lit "v10"))),
                          Ident («namespace».Short (implode (lit "v9")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v8"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                                    Ident («namespace».Short (implode (lit "v46")))],
                                Ident («namespace».Short (implode (lit "v8")))])],
                      Ident («namespace».Short (implode (lit "v9")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v11"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v46"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Ident («namespace».Short (implode (lit "v11")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v12")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Ident («namespace».Short (implode (lit "v16"))),
                          Ident («namespace».Short (implode (lit "v15")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v14"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                                    Ident («namespace».Short (implode (lit "v46")))],
                                Ident («namespace».Short (implode (lit "v14")))])],
                      Ident («namespace».Short (implode (lit "v15")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v46"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                          [Ident («namespace».Short (implode (lit "v19"))),
                            Ident («namespace».Short (implode (lit "v18"))),
                            Ident («namespace».Short (implode (lit "v17")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v18")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v17")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v46"))),
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                            [Ident («namespace».Short (implode (lit "v22"))),
                              Ident («namespace».Short (implode (lit "v21"))),
                              Ident («namespace».Short (implode (lit "v20")))]])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                              Ident («namespace».Short (implode (lit "v46")))],
                          Ident («namespace».Short (implode (lit "v22")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v21")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v20")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v46"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Ident («namespace».Short (implode (lit "v27"))),
                            Ident («namespace».Short (implode (lit "v26")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v27")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v25"))
                            (Mat (Ident («namespace».Short (implode (lit "v25"))))
                              [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                                          Ident («namespace».Short (implode (lit "v46")))],
                                      Ident («namespace».Short (implode (lit "v23")))])])],
                      Ident («namespace».Short (implode (lit "v26")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v46"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Ident («namespace».Short (implode (lit "v30"))),
                            Ident («namespace».Short (implode (lit "v29"))),
                            Ident («namespace».Short (implode (lit "v28")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v29")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v28")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v46"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Ident («namespace».Short (implode (lit "v36")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                            Ident («namespace».Short (implode (lit "v46")))],
                        Ident («namespace».Short (implode (lit "v36")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v35"))
                            (Mat (Ident («namespace».Short (implode (lit "v35"))))
                              [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                                                Ident («namespace».Short (implode (lit "v46")))],
                                            Ident («namespace».Short (implode (lit "v31")))])])])],
                      Ident («namespace».Short (implode (lit "v37")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                        [Ident («namespace».Short (implode (lit "v39"))),
                          Ident («namespace».Short (implode (lit "v38")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v39")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                        [Ident («namespace».Short (implode (lit "v41"))),
                          Ident («namespace».Short (implode (lit "v40")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v41")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                        [Ident («namespace».Short (implode (lit "v43"))),
                          Ident («namespace».Short (implode (lit "v42")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v42")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v46"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                        [Ident («namespace».Short (implode (lit "v45"))),
                          Ident («namespace».Short (implode (lit "v44")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_every_exp"))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v45")))]))]))]
    (implode (lit "ast_every_exp"))

/- HOL4: from_cakeProg_env_53 = write «ast_every_exp» ast_every_exp_v from_cakeProg_env_52 -/
def from_cakeProg_env_53 : sem_env v :=
  write (implode (lit "ast_every_exp")) ast_every_exp_v from_cakeProg_env_52

/- HOL4: source_dce_is_open_v =
  Closure (merge_env from_cakeProg_env_53 (merge_env from_flatProg_env_54 init_env)) «v33»
    (Mat (Var (Short «v33»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_dce_is_open_v : v :=
  Closure (merge_env from_cakeProg_env_53 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v33"))
    (Mat (Ident («namespace».Short (implode (lit "v33"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_54 = write «source_dce_is_open» source_dce_is_open_v from_cakeProg_env_53 -/
def from_cakeProg_env_54 : sem_env v :=
  write (implode (lit "source_dce_is_open")) source_dce_is_open_v from_cakeProg_env_53

/- HOL4: source_dce_no_open_v =
  Closure (merge_env from_cakeProg_env_54 (merge_env from_flatProg_env_54 init_env)) «v2»
    (App Opapp
       [App Opapp
          [Var (Short «ast_every_exp»);
           Fun «v1» (App (Arith Not BoolT) [App Opapp [Var (Short «source_dce_is_open»); Var (Short «v1»)]])];
        Var (Short «v2»)]) -/
def source_dce_no_open_v : v :=
  Closure (merge_env from_cakeProg_env_54 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "ast_every_exp"))),
            Fun (implode (lit "v1"))
              (App (Arith ast.Not BoolT)
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_is_open"))),
                      Ident («namespace».Short (implode (lit "v1")))]])],
        Ident («namespace».Short (implode (lit "v2")))])

/- HOL4: from_cakeProg_env_55 = write «source_dce_no_open» source_dce_no_open_v from_cakeProg_env_54 -/
def from_cakeProg_env_55 : sem_env v :=
  write (implode (lit "source_dce_no_open")) source_dce_no_open_v from_cakeProg_env_54

/- HOL4: source_dce_open_free_dec_v =
  Recclosure (merge_env from_cakeProg_env_55 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_open_free_dec»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          App Opapp [Var (Short «source_dce_no_open»); Var (Short «v1»)]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v10»; Pvar «v9»],
          App Opapp
            [App Opapp
               [Var (Long «List» (Short «all»));
                Fun «v8»
                  (Mat (Var (Short «v8»))
                     [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                       Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           App Opapp [Var (Short «source_dce_no_open»); Var (Short «v4»)])])])]; Var (Short «v9»)]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v12»; Pvar «v11»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v21»; Pvar «v20»],
          App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v20»)]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v23»; Pvar «v22»],
          Log Andalso (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v23»)])
            (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v22»)]));
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v24»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v26»; Pvar «v25»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_open_free_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_open_free_dec»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v1»)]))])] «source_dce_open_free_dec» -/
def source_dce_open_free_dec_v : v :=
  Recclosure (merge_env from_cakeProg_env_55 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_open_free_dec"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                  Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                      Fun (implode (lit "v8"))
                        (Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Mat (Ident («namespace».Short (implode (lit "v6"))))
                                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                                        Ident («namespace».Short (implode (lit "v4")))])])])],
                  Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                  Pvar (implode (lit "v13"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                  Ident («namespace».Short (implode (lit "v20")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v23")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v22")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v24"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_open_free_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_dec"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_open_free_dec"))

/- HOL4: source_dce_open_free_decs_v =
  Recclosure (merge_env from_cakeProg_env_55 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_open_free_dec»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          App Opapp [Var (Short «source_dce_no_open»); Var (Short «v1»)]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v10»; Pvar «v9»],
          App Opapp
            [App Opapp
               [Var (Long «List» (Short «all»));
                Fun «v8»
                  (Mat (Var (Short «v8»))
                     [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                       Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           App Opapp [Var (Short «source_dce_no_open»); Var (Short «v4»)])])])]; Var (Short «v9»)]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v12»; Pvar «v11»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v21»; Pvar «v20»],
          App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v20»)]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v23»; Pvar «v22»],
          Log Andalso (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v23»)])
            (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v22»)]));
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v24»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v26»; Pvar «v25»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_open_free_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_open_free_dec»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_open_free_decs»); Var (Short «v1»)]))])] «source_dce_open_free_decs» -/
def source_dce_open_free_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_55 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_open_free_dec"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                  Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                      Fun (implode (lit "v8"))
                        (Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Mat (Ident («namespace».Short (implode (lit "v6"))))
                                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_no_open"))),
                                        Ident («namespace».Short (implode (lit "v4")))])])])],
                  Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                  Pvar (implode (lit "v13"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                  Ident («namespace».Short (implode (lit "v20")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v23")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v22")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v24"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_open_free_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_dec"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_open_free_decs"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_open_free_decs"))

/- HOL4: from_cakeProg_env_56 =
  write «source_dce_open_free_dec» source_dce_open_free_dec_v
    (write «source_dce_open_free_decs» source_dce_open_free_decs_v from_cakeProg_env_55) -/
def from_cakeProg_env_56 : sem_env v :=
  write (implode (lit "source_dce_open_free_dec")) source_dce_open_free_dec_v
    (write (implode (lit "source_dce_open_free_decs")) source_dce_open_free_decs_v from_cakeProg_env_55)

/- HOL4: from_cakeProg_env_57 = write_cons «Names» (1,TypeStamp «Names» 159 0) from_cakeProg_env_56 -/
def from_cakeProg_env_57 : sem_env v :=
  write_cons (implode (lit "Names")) (1, TypeStamp (implode (lit "Names")) 159 0) from_cakeProg_env_56

/- HOL4: source_dce_is_used_v =
  Closure (merge_env from_cakeProg_env_57 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp
              [Var (Long «Option» (Short «isSome»));
               App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v3»)]])])) -/
def source_dce_is_used_v : v :=
  Closure (merge_env from_cakeProg_env_57 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome")))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))]])]))

/- HOL4: from_cakeProg_env_58 = write «source_dce_is_used» source_dce_is_used_v from_cakeProg_env_57 -/
def from_cakeProg_env_58 : sem_env v :=
  write (implode (lit "source_dce_is_used")) source_dce_is_used_v from_cakeProg_env_57

/- HOL4: source_dce_upd_alist_v =
  Recclosure (merge_env from_cakeProg_env_58 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_upd_alist»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],
                Con (SOME (Short «::»)) [Con NONE [Var (Short «v6»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Equality [Var (Short «v2»); Var (Short «v6»)])
                      (Con (SOME (Short «::»)) [Con NONE [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v3»)])
                      (Con (SOME (Short «::»))
                         [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_upd_alist»); Var (Short «v3»)]; Var (Short «v6»)];
                             Var (Short «v7»)]]))])])))] «source_dce_upd_alist» -/
def source_dce_upd_alist_v : v :=
  Recclosure (merge_env from_cakeProg_env_58 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_upd_alist"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v6")))])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v3")))])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_dce_upd_alist"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v7")))]]))])])))]
    (implode (lit "source_dce_upd_alist"))

/- HOL4: from_cakeProg_env_59 = write «source_dce_upd_alist» source_dce_upd_alist_v from_cakeProg_env_58 -/
def from_cakeProg_env_59 : sem_env v :=
  write (implode (lit "source_dce_upd_alist")) source_dce_upd_alist_v from_cakeProg_env_58

/- HOL4: source_dce_insert_mod_v =
  Closure (merge_env from_cakeProg_env_59 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «Names»)) [Pvar «v1»],
               Con (SOME (Short «Names»))
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «source_dce_upd_alist»); Var (Short «v1»)]; Var (Short «v2»)];
                     Var (Short «v3»)]])]))) -/
def source_dce_insert_mod_v : v :=
  Closure (merge_env from_cakeProg_env_59 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Names")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Names"))))
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_upd_alist"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v3")))]])])))

/- HOL4: from_cakeProg_env_60 = write «source_dce_insert_mod» source_dce_insert_mod_v from_cakeProg_env_59 -/
def from_cakeProg_env_60 : sem_env v :=
  write (implode (lit "source_dce_insert_mod")) source_dce_insert_mod_v from_cakeProg_env_59

/- HOL4: ∀x_1_x1_1_ v.
    SOURCE_DCE_LONG_NAMES_TYPE (Names x_1_x1_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Names» 159 0)) [v1_1] ∧
      LIST_TYPE
        (PAIR_TYPE STRING_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
        x_1_x1_1_ v1_1 -/
def SOURCE_DCE_LONG_NAMES_TYPE : long_names → semanticPrimitives.v → Prop
  | Names x_1_x1_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Names")) 159 0)) [v1_1] ∧
        LIST_TYPE
          (PAIR_TYPE STRING_TYPE (PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE))
          x_1_x1_1_ v1_1

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_dce_empty_names_v : v := (HOL.Aux.specPick fun x => PAIR_TYPE (FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE) SOURCE_DCE_LONG_NAMES_TYPE empty_names x ∧
  ∀ (po' : Nat → Nat → Prop),
    ∃ refs' po'',
      eval_rel
          (build_state
            [W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0],
              W8array
                [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                  n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
              Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
              W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
              Refv isEOF_init_val,
              Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
              Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
            po')
          (merge_env from_cakeProg_env_60 (merge_env from_flatProg_env_54 init_env))
          (Con none
            [Ident («namespace».Short (implode (lit "fempty"))),
              Con (some («namespace».Short (implode (lit "Names"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state
            (APPEND
              [W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0],
                W8array
                  [n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0,
                    n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0, n2w 0],
                Refv init_type_constants_v, Refv init_term_constants_v, Refv init_axioms_v, Refv init_context_v,
                W8array [n2w 0], Refv count_init_val, Refv freq_init_val, Refv (Conv (some (ExnStamp 0)) []),
                Refv isEOF_init_val,
                Refv (Conv (some (TypeStamp (implode (lit "Inl")) 4 0)) [Litv (StrLit (implode []))]),
                Refv errorMessage_init_val, Refv Repl_init_readNextString_v]
              refs')
            po'')
          x ∧
        (no_change_refs
            (Con none
              [Ident («namespace».Short (implode (lit "fempty"))),
                Con (some («namespace».Short (implode (lit "Names"))))
                  [Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_61 = write «source_dce_empty_names» source_dce_empty_names_v from_cakeProg_env_60 -/
def from_cakeProg_env_61 : sem_env v :=
  write (implode (lit "source_dce_empty_names")) source_dce_empty_names_v from_cakeProg_env_60

/- HOL4: source_dce_lookup_mod_v =
  Closure (merge_env from_cakeProg_env_61 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Names»)) [Pvar «v2»],
            Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v3»)])
              [(Pcon (SOME (Short «None»)) [],Var (Short «source_dce_empty_names»));
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])])) -/
def source_dce_lookup_mod_v : v :=
  Closure (merge_env from_cakeProg_env_61 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Names")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "source_dce_empty_names")))),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Ident («namespace».Short (implode (lit "v1"))))])]))

/- HOL4: from_cakeProg_env_62 = write «source_dce_lookup_mod» source_dce_lookup_mod_v from_cakeProg_env_61 -/
def from_cakeProg_env_62 : sem_env v :=
  write (implode (lit "source_dce_lookup_mod")) source_dce_lookup_mod_v from_cakeProg_env_61

/- HOL4: source_dce_add_name_v =
  Recclosure (merge_env from_cakeProg_env_62 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_add_name»,«v7»,
      Fun «v6»
        (Mat (Var (Short «v7»))
           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
                 Con NONE
                   [App Opapp
                      [App Opapp [Var (Short «fupdate»); Var (Short «v5»)]; Con NONE [Var (Short «v1»); Con NONE []]];
                    Var (Short «v4»)]);
                (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
                 Con NONE
                   [Var (Short «v5»);
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «source_dce_insert_mod»); Var (Short «v4»)]; Var (Short «v3»)];
                       App Opapp
                         [App Opapp
                            [Var (Short «source_dce_add_name»);
                             App Opapp
                               [App Opapp [Var (Short «source_dce_lookup_mod»); Var (Short «v4»)]; Var (Short «v3»)]];
                          Var (Short «v2»)]]])])]))] «source_dce_add_name» -/
def source_dce_add_name_v : v :=
  Recclosure (merge_env from_cakeProg_env_62 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_add_name"), implode (lit "v7"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [Pvar (implode (lit "v1"))],
                      Con none
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con none [Ident («namespace».Short (implode (lit "v1"))), Con none []]],
                          Ident («namespace».Short (implode (lit "v4")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v5"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_insert_mod"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_lookup_mod"))),
                                              Ident («namespace».Short (implode (lit "v4")))],
                                          Ident («namespace».Short (implode (lit "v3")))]],
                                  Ident («namespace».Short (implode (lit "v2")))]]])])]))]
    (implode (lit "source_dce_add_name"))

/- HOL4: from_cakeProg_env_63 = write «source_dce_add_name» source_dce_add_name_v from_cakeProg_env_62 -/
def from_cakeProg_env_63 : sem_env v :=
  write (implode (lit "source_dce_add_name")) source_dce_add_name_v from_cakeProg_env_62

/- HOL4: source_dce_free_vars_funs_v =
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_free_vars»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Mat (Var (Short «v40»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v1»)]);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v3»)]]; Var (Short «v2»)]);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Var (Short «v39»));
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v5»)]);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v7»],
                    If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v7»)]; Var (Short «v38»)])
                      (Var (Short «v39»))
                      (App Opapp
                         [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                          Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v7»)]]));
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v9»; Pvar «v8»],
                    App Opapp
                      [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                       Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v9»); Var (Short «v8»)]])]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v12»; Pvar «v11»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «source_dce_free_vars»);
                         Con (SOME (Short «::»)) [Var (Short «v12»); Var (Short «v38»)]]; Var (Short «v39»)];
                   Var (Short «v11»)]);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v13»)]);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v16»)]]; Var (Short «v15»)]);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                               Var (Short «v20»)]]; Var (Short «v19»)]]; Var (Short «v18»)]);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v22»; Pvar «v21»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v22»)]]; Var (Short «v21»)]);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                Mat (Var (Short «v26»))
                  [(Pcon (SOME (Short «None»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «source_dce_free_vars»);
                             Con (SOME (Short «::»)) [Var (Short «v23»); Var (Short «v38»)]];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)])]);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v29»; Pvar «v28»],
                Let (SOME «v27»)
                  (App ListAppend
                     [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v29»)];
                      Var (Short «v38»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v27»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v27»)]; Var (Short «v39»)];
                            Var (Short «v28»)]]; Var (Short «v29»)]));
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v31»; Pvar «v30»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v31»)]);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v33»; Pvar «v32»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v33»)]);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v35»; Pvar «v34»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v34»)]);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v37»; Pvar «v36»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v37»)])])));
     («source_dce_free_vars_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])));
     («source_dce_free_vars_pes»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v5»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «source_dce_free_vars»);
                                   App ListAppend
                                     [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]; Var (Short «v5»)]];
                                Var (Short «v6»)]; Var (Short «v1»)]]; Var (Short «v3»)])])])));
     («source_dce_free_vars_funs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v7»)];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «source_dce_free_vars»);
                                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v7»)]]; Var (Short «v8»)];
                                 Var (Short «v1»)]]; Var (Short «v5»)])])])])))] «source_dce_free_vars_funs» -/
def source_dce_free_vars_funs_v : v :=
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_free_vars"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Mat (Ident («namespace».Short (implode (lit "v40"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v1")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Ident («namespace».Short (implode (lit "v39")))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v7"))],
                        ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "member")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v38")))])
                          (Ident («namespace».Short (implode (lit "v39"))))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Ident («namespace».Short (implode (lit "v7")))]])),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                Ident («namespace».Short (implode (lit "v39")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Ident («namespace».Short (implode (lit "v38")))]],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v11")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v13")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v16")))]],
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Ident («namespace».Short (implode (lit "v20")))]],
                              Ident («namespace».Short (implode (lit "v19")))]],
                      Ident («namespace».Short (implode (lit "v18")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v22")))]],
                      Ident («namespace».Short (implode (lit "v21")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v23"))),
                                        Ident («namespace».Short (implode (lit "v38")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                  Let (some (implode (lit "v27")))
                    (App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v38")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                        Ident («namespace».Short (implode (lit "v27")))],
                                    Ident («namespace».Short (implode (lit "v39")))],
                                Ident («namespace».Short (implode (lit "v28")))]],
                        Ident («namespace».Short (implode (lit "v29")))])),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v31")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v33")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v34")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v37")))])]))),
      (implode (lit "source_dce_free_vars_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v4")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])]))),
      (implode (lit "source_dce_free_vars_pes"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v3")))])])]))),
      (implode (lit "source_dce_free_vars_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v8")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v5")))])])])])))]
    (implode (lit "source_dce_free_vars_funs"))

/- HOL4: source_dce_free_vars_list_v =
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_free_vars»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Mat (Var (Short «v40»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v1»)]);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v3»)]]; Var (Short «v2»)]);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Var (Short «v39»));
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v5»)]);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v7»],
                    If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v7»)]; Var (Short «v38»)])
                      (Var (Short «v39»))
                      (App Opapp
                         [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                          Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v7»)]]));
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v9»; Pvar «v8»],
                    App Opapp
                      [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                       Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v9»); Var (Short «v8»)]])]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v12»; Pvar «v11»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «source_dce_free_vars»);
                         Con (SOME (Short «::»)) [Var (Short «v12»); Var (Short «v38»)]]; Var (Short «v39»)];
                   Var (Short «v11»)]);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v13»)]);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v16»)]]; Var (Short «v15»)]);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                               Var (Short «v20»)]]; Var (Short «v19»)]]; Var (Short «v18»)]);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v22»; Pvar «v21»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v22»)]]; Var (Short «v21»)]);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                Mat (Var (Short «v26»))
                  [(Pcon (SOME (Short «None»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «source_dce_free_vars»);
                             Con (SOME (Short «::»)) [Var (Short «v23»); Var (Short «v38»)]];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)])]);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v29»; Pvar «v28»],
                Let (SOME «v27»)
                  (App ListAppend
                     [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v29»)];
                      Var (Short «v38»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v27»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v27»)]; Var (Short «v39»)];
                            Var (Short «v28»)]]; Var (Short «v29»)]));
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v31»; Pvar «v30»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v31»)]);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v33»; Pvar «v32»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v33»)]);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v35»; Pvar «v34»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v34»)]);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v37»; Pvar «v36»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v37»)])])));
     («source_dce_free_vars_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])));
     («source_dce_free_vars_pes»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v5»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «source_dce_free_vars»);
                                   App ListAppend
                                     [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]; Var (Short «v5»)]];
                                Var (Short «v6»)]; Var (Short «v1»)]]; Var (Short «v3»)])])])));
     («source_dce_free_vars_funs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v7»)];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «source_dce_free_vars»);
                                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v7»)]]; Var (Short «v8»)];
                                 Var (Short «v1»)]]; Var (Short «v5»)])])])])))] «source_dce_free_vars_list» -/
def source_dce_free_vars_list_v : v :=
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_free_vars"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Mat (Ident («namespace».Short (implode (lit "v40"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v1")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Ident («namespace».Short (implode (lit "v39")))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v7"))],
                        ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "member")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v38")))])
                          (Ident («namespace».Short (implode (lit "v39"))))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Ident («namespace».Short (implode (lit "v7")))]])),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                Ident («namespace».Short (implode (lit "v39")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Ident («namespace».Short (implode (lit "v38")))]],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v11")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v13")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v16")))]],
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Ident («namespace».Short (implode (lit "v20")))]],
                              Ident («namespace».Short (implode (lit "v19")))]],
                      Ident («namespace».Short (implode (lit "v18")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v22")))]],
                      Ident («namespace».Short (implode (lit "v21")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v23"))),
                                        Ident («namespace».Short (implode (lit "v38")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                  Let (some (implode (lit "v27")))
                    (App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v38")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                        Ident («namespace».Short (implode (lit "v27")))],
                                    Ident («namespace».Short (implode (lit "v39")))],
                                Ident («namespace».Short (implode (lit "v28")))]],
                        Ident («namespace».Short (implode (lit "v29")))])),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v31")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v33")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v34")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v37")))])]))),
      (implode (lit "source_dce_free_vars_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v4")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])]))),
      (implode (lit "source_dce_free_vars_pes"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v3")))])])]))),
      (implode (lit "source_dce_free_vars_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v8")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v5")))])])])])))]
    (implode (lit "source_dce_free_vars_list"))

/- HOL4: source_dce_free_vars_pes_v =
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_free_vars»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Mat (Var (Short «v40»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v1»)]);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v3»)]]; Var (Short «v2»)]);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Var (Short «v39»));
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v5»)]);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v7»],
                    If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v7»)]; Var (Short «v38»)])
                      (Var (Short «v39»))
                      (App Opapp
                         [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                          Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v7»)]]));
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v9»; Pvar «v8»],
                    App Opapp
                      [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                       Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v9»); Var (Short «v8»)]])]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v12»; Pvar «v11»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «source_dce_free_vars»);
                         Con (SOME (Short «::»)) [Var (Short «v12»); Var (Short «v38»)]]; Var (Short «v39»)];
                   Var (Short «v11»)]);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v13»)]);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v16»)]]; Var (Short «v15»)]);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                               Var (Short «v20»)]]; Var (Short «v19»)]]; Var (Short «v18»)]);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v22»; Pvar «v21»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v22»)]]; Var (Short «v21»)]);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                Mat (Var (Short «v26»))
                  [(Pcon (SOME (Short «None»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «source_dce_free_vars»);
                             Con (SOME (Short «::»)) [Var (Short «v23»); Var (Short «v38»)]];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)])]);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v29»; Pvar «v28»],
                Let (SOME «v27»)
                  (App ListAppend
                     [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v29»)];
                      Var (Short «v38»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v27»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v27»)]; Var (Short «v39»)];
                            Var (Short «v28»)]]; Var (Short «v29»)]));
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v31»; Pvar «v30»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v31»)]);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v33»; Pvar «v32»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v33»)]);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v35»; Pvar «v34»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v34»)]);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v37»; Pvar «v36»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v37»)])])));
     («source_dce_free_vars_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])));
     («source_dce_free_vars_pes»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v5»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «source_dce_free_vars»);
                                   App ListAppend
                                     [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]; Var (Short «v5»)]];
                                Var (Short «v6»)]; Var (Short «v1»)]]; Var (Short «v3»)])])])));
     («source_dce_free_vars_funs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v7»)];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «source_dce_free_vars»);
                                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v7»)]]; Var (Short «v8»)];
                                 Var (Short «v1»)]]; Var (Short «v5»)])])])])))] «source_dce_free_vars_pes» -/
def source_dce_free_vars_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_free_vars"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Mat (Ident («namespace».Short (implode (lit "v40"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v1")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Ident («namespace».Short (implode (lit "v39")))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v7"))],
                        ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "member")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v38")))])
                          (Ident («namespace».Short (implode (lit "v39"))))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Ident («namespace».Short (implode (lit "v7")))]])),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                Ident («namespace».Short (implode (lit "v39")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Ident («namespace».Short (implode (lit "v38")))]],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v11")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v13")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v16")))]],
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Ident («namespace».Short (implode (lit "v20")))]],
                              Ident («namespace».Short (implode (lit "v19")))]],
                      Ident («namespace».Short (implode (lit "v18")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v22")))]],
                      Ident («namespace».Short (implode (lit "v21")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v23"))),
                                        Ident («namespace».Short (implode (lit "v38")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                  Let (some (implode (lit "v27")))
                    (App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v38")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                        Ident («namespace».Short (implode (lit "v27")))],
                                    Ident («namespace».Short (implode (lit "v39")))],
                                Ident («namespace».Short (implode (lit "v28")))]],
                        Ident («namespace».Short (implode (lit "v29")))])),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v31")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v33")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v34")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v37")))])]))),
      (implode (lit "source_dce_free_vars_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v4")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])]))),
      (implode (lit "source_dce_free_vars_pes"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v3")))])])]))),
      (implode (lit "source_dce_free_vars_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v8")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v5")))])])])])))]
    (implode (lit "source_dce_free_vars_pes"))

/- HOL4: source_dce_free_vars_v =
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_free_vars»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Mat (Var (Short «v40»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v1»)]);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v3»)]]; Var (Short «v2»)]);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Var (Short «v39»));
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v5»)]);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v7»],
                    If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v7»)]; Var (Short «v38»)])
                      (Var (Short «v39»))
                      (App Opapp
                         [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                          Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v7»)]]));
                   (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v9»; Pvar «v8»],
                    App Opapp
                      [App Opapp [Var (Short «source_dce_add_name»); Var (Short «v39»)];
                       Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v9»); Var (Short «v8»)]])]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v12»; Pvar «v11»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «source_dce_free_vars»);
                         Con (SOME (Short «::»)) [Var (Short «v12»); Var (Short «v38»)]]; Var (Short «v39»)];
                   Var (Short «v11»)]);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v13»)]);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v16»)]]; Var (Short «v15»)]);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                            App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                               Var (Short «v20»)]]; Var (Short «v19»)]]; Var (Short «v18»)]);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v22»; Pvar «v21»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v38»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                         Var (Short «v22»)]]; Var (Short «v21»)]);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                Mat (Var (Short «v26»))
                  [(Pcon (SOME (Short «None»)) [],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «source_dce_free_vars»);
                             Con (SOME (Short «::»)) [Var (Short «v23»); Var (Short «v38»)]];
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                             Var (Short «v25»)]]; Var (Short «v24»)])]);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v29»; Pvar «v28»],
                Let (SOME «v27»)
                  (App ListAppend
                     [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v29»)];
                      Var (Short «v38»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v27»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v27»)]; Var (Short «v39»)];
                            Var (Short «v28»)]]; Var (Short «v29»)]));
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v31»; Pvar «v30»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v31»)]);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v33»; Pvar «v32»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v33»)]);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v35»; Pvar «v34»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v34»)]);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v37»; Pvar «v36»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v38»)]; Var (Short «v39»)];
                   Var (Short «v37»)])])));
     («source_dce_free_vars_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «source_dce_free_vars_list»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                         Var (Short «v2»)]]; Var (Short «v1»)])])));
     («source_dce_free_vars_pes»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «source_dce_free_vars_pes»); Var (Short «v5»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «source_dce_free_vars»);
                                   App ListAppend
                                     [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]; Var (Short «v5»)]];
                                Var (Short «v6»)]; Var (Short «v1»)]]; Var (Short «v3»)])])])));
     («source_dce_free_vars_funs»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_free_vars_funs»); Var (Short «v7»)];
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «source_dce_free_vars»);
                                       Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v7»)]]; Var (Short «v8»)];
                                 Var (Short «v1»)]]; Var (Short «v5»)])])])])))] «source_dce_free_vars» -/
def source_dce_free_vars_v : v :=
  Recclosure (merge_env from_cakeProg_env_63 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_free_vars"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Mat (Ident («namespace».Short (implode (lit "v40"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v1")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Ident («namespace».Short (implode (lit "v39")))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v10"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Pvar (implode (lit "v7"))],
                        ast.If
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "member")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v38")))])
                          (Ident («namespace».Short (implode (lit "v39"))))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Ident («namespace».Short (implode (lit "v7")))]])),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_add_name"))),
                                Ident («namespace».Short (implode (lit "v39")))],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Ident («namespace».Short (implode (lit "v38")))]],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v11")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v13")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v16")))]],
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))],
                                      Ident («namespace».Short (implode (lit "v20")))]],
                              Ident («namespace».Short (implode (lit "v19")))]],
                      Ident («namespace».Short (implode (lit "v18")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v38")))],
                                  Ident («namespace».Short (implode (lit "v39")))],
                              Ident («namespace».Short (implode (lit "v22")))]],
                      Ident («namespace».Short (implode (lit "v21")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  Mat (Ident («namespace».Short (implode (lit "v26"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v23"))),
                                        Ident («namespace».Short (implode (lit "v38")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            Ident («namespace».Short (implode (lit "v38")))],
                                        Ident («namespace».Short (implode (lit "v39")))],
                                    Ident («namespace».Short (implode (lit "v25")))]],
                            Ident («namespace».Short (implode (lit "v24")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                  Let (some (implode (lit "v27")))
                    (App ListAppend
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v38")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                        Ident («namespace».Short (implode (lit "v27")))],
                                    Ident («namespace».Short (implode (lit "v39")))],
                                Ident («namespace».Short (implode (lit "v28")))]],
                        Ident («namespace».Short (implode (lit "v29")))])),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v31")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v33")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v34")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v37")))])]))),
      (implode (lit "source_dce_free_vars_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v4")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_free_vars_list"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])]))),
      (implode (lit "source_dce_free_vars_pes"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_free_vars_pes"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v3")))])])]))),
      (implode (lit "source_dce_free_vars_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v8")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Ident («namespace».Short (implode (lit "v7")))]],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v5")))])])])])))]
    (implode (lit "source_dce_free_vars"))

/- HOL4: from_cakeProg_env_64 =
  write «source_dce_free_vars» source_dce_free_vars_v
    (write «source_dce_free_vars_list» source_dce_free_vars_list_v
       (write «source_dce_free_vars_pes» source_dce_free_vars_pes_v
          (write «source_dce_free_vars_funs» source_dce_free_vars_funs_v from_cakeProg_env_63))) -/
def from_cakeProg_env_64 : sem_env v :=
  write (implode (lit "source_dce_free_vars")) source_dce_free_vars_v
    (write (implode (lit "source_dce_free_vars_list")) source_dce_free_vars_list_v
      (write (implode (lit "source_dce_free_vars_pes")) source_dce_free_vars_pes_v
        (write (implode (lit "source_dce_free_vars_funs")) source_dce_free_vars_funs_v from_cakeProg_env_63)))

/- HOL4: source_dce_union_longs_v =
  Recclosure (merge_env from_cakeProg_env_64 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_union_names»,«v1»,
      Fun «v2»
        (Con NONE
           [App Opapp
              [App Opapp [Var (Long «Map» (Short «union»)); App Opapp [Var (Short «fst»); Var (Short «v1»)]];
               App Opapp [Var (Short «fst»); Var (Short «v2»)]];
            App Opapp
              [App Opapp [Var (Short «source_dce_union_longs»); App Opapp [Var (Short «snd»); Var (Short «v1»)]];
               App Opapp [Var (Short «snd»); Var (Short «v2»)]]]));
     («source_dce_union_longs»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Names»)) [Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp [Var (Short «source_dce_union_longs»); Con (SOME (Short «Names»)) [Var (Short «v3»)]];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_insert_mod»); Var (Short «v7»)]; Var (Short «v2»)];
                           App Opapp
                             [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v1»)];
                              App Opapp
                                [App Opapp [Var (Short «source_dce_lookup_mod»); Var (Short «v7»)]; Var (Short «v2»)]]]])])])]))]
    «source_dce_union_longs» -/
def source_dce_union_longs_v : v :=
  Recclosure (merge_env from_cakeProg_env_64 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_union_names"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (Con none
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "union")))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v2")))]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_union_longs"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "snd"))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "snd"))),
                      Ident («namespace».Short (implode (lit "v2")))]]])),
      (implode (lit "source_dce_union_longs"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Names")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v7")))),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_union_longs"))),
                                    Con (some («namespace».Short (implode (lit "Names"))))
                                      [Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_insert_mod"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_dce_lookup_mod"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v2")))]]]])])])]))]
    (implode (lit "source_dce_union_longs"))

/- HOL4: source_dce_union_names_v =
  Recclosure (merge_env from_cakeProg_env_64 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_union_names»,«v1»,
      Fun «v2»
        (Con NONE
           [App Opapp
              [App Opapp [Var (Long «Map» (Short «union»)); App Opapp [Var (Short «fst»); Var (Short «v1»)]];
               App Opapp [Var (Short «fst»); Var (Short «v2»)]];
            App Opapp
              [App Opapp [Var (Short «source_dce_union_longs»); App Opapp [Var (Short «snd»); Var (Short «v1»)]];
               App Opapp [Var (Short «snd»); Var (Short «v2»)]]]));
     («source_dce_union_longs»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Names»)) [Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp [Var (Short «source_dce_union_longs»); Con (SOME (Short «Names»)) [Var (Short «v3»)]];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «source_dce_insert_mod»); Var (Short «v7»)]; Var (Short «v2»)];
                           App Opapp
                             [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v1»)];
                              App Opapp
                                [App Opapp [Var (Short «source_dce_lookup_mod»); Var (Short «v7»)]; Var (Short «v2»)]]]])])])]))]
    «source_dce_union_names» -/
def source_dce_union_names_v : v :=
  Recclosure (merge_env from_cakeProg_env_64 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_union_names"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (Con none
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "union")))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v2")))]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_union_longs"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "snd"))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "snd"))),
                      Ident («namespace».Short (implode (lit "v2")))]]])),
      (implode (lit "source_dce_union_longs"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Names")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v7")))),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_union_longs"))),
                                    Con (some («namespace».Short (implode (lit "Names"))))
                                      [Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_insert_mod"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_dce_lookup_mod"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v2")))]]]])])])]))]
    (implode (lit "source_dce_union_names"))

/- HOL4: from_cakeProg_env_65 =
  write «source_dce_union_names» source_dce_union_names_v
    (write «source_dce_union_longs» source_dce_union_longs_v from_cakeProg_env_64) -/
def from_cakeProg_env_65 : sem_env v :=
  write (implode (lit "source_dce_union_names")) source_dce_union_names_v
    (write (implode (lit "source_dce_union_longs")) source_dce_union_longs_v from_cakeProg_env_64)

/- HOL4: source_dce_free_vars_dec_v =
  Closure (merge_env from_cakeProg_env_65 (merge_env from_flatProg_env_54 init_env)) «v22»
    (Fun «v23»
       (Mat (Var (Short «v23»))
          [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «source_dce_free_vars»); Con (SOME (Short «[]»)) []]; Var (Short «v22»)];
               Var (Short «v1»)]);
           (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
            App Opapp
              [App Opapp
                 [App Opapp
                    [Var (Short «source_dce_free_vars_funs»);
                     App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v4»)]];
                  Var (Short «v22»)]; Var (Short «v4»)]);
           (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],Var (Short «v22»));
           (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],Var (Short «v22»))])) -/
def source_dce_free_vars_dec_v : v :=
  Closure (merge_env from_cakeProg_env_65 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v22"))
    (Fun (implode (lit "v23"))
      (Mat (Ident («namespace».Short (implode (lit "v23"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_free_vars"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v22")))],
                Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_free_vars_funs"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Ident («namespace».Short (implode (lit "v22")))],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
              [Pvar (implode (lit "v19"))],
            Ident («namespace».Short (implode (lit "v22")))),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
            Ident («namespace».Short (implode (lit "v22"))))]))

/- HOL4: from_cakeProg_env_66 = write «source_dce_free_vars_dec» source_dce_free_vars_dec_v from_cakeProg_env_65 -/
def from_cakeProg_env_66 : sem_env v :=
  write (implode (lit "source_dce_free_vars_dec")) source_dce_free_vars_dec_v from_cakeProg_env_65

/- HOL4: source_dce_delete_name_v =
  Closure (merge_env from_cakeProg_env_66 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            Con NONE
              [App Opapp [App Opapp [Var (Long «Map» (Short «delete»)); Var (Short «v2»)]; Var (Short «v3»)];
               Var (Short «v1»)])])) -/
def source_dce_delete_name_v : v :=
  Closure (merge_env from_cakeProg_env_66 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con none
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "delete")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_cakeProg_env_67 = write «source_dce_delete_name» source_dce_delete_name_v from_cakeProg_env_66 -/
def from_cakeProg_env_67 : sem_env v :=
  write (implode (lit "source_dce_delete_name")) source_dce_delete_name_v from_cakeProg_env_66

/- HOL4: source_dce_delete_names_v =
  Recclosure (merge_env from_cakeProg_env_67 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_delete_names»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «source_dce_delete_names»);
                   App Opapp [App Opapp [Var (Short «source_dce_delete_name»); Var (Short «v4»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «source_dce_delete_names» -/
def source_dce_delete_names_v : v :=
  Recclosure (merge_env from_cakeProg_env_67 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_delete_names"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_delete_names"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_dce_delete_name"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "source_dce_delete_names"))

/- HOL4: from_cakeProg_env_68 = write «source_dce_delete_names» source_dce_delete_names_v from_cakeProg_env_67 -/
def from_cakeProg_env_68 : sem_env v :=
  write (implode (lit "source_dce_delete_names")) source_dce_delete_names_v from_cakeProg_env_67

/- HOL4: source_dce_dec_binds_v =
  Closure (merge_env from_cakeProg_env_68 (merge_env from_flatProg_env_54 init_env)) «v22»
    (Mat (Var (Short «v22»))
       [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]);
        (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
         App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v4»)]);
        (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
         Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
         Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],Con (SOME (Short «[]»)) [])]) -/
def source_dce_dec_binds_v : v :=
  Closure (merge_env from_cakeProg_env_68 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v22"))
    (Mat (Ident («namespace».Short (implode (lit "v22"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
              Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "fst")))],
              Ident («namespace».Short (implode (lit "v4")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
            [Pvar (implode (lit "v19"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v19"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "[]")))) [])])

/- HOL4: from_cakeProg_env_69 = write «source_dce_dec_binds» source_dce_dec_binds_v from_cakeProg_env_68 -/
def from_cakeProg_env_69 : sem_env v :=
  write (implode (lit "source_dce_dec_binds")) source_dce_dec_binds_v from_cakeProg_env_68

/- HOL4: source_dce_update_names_v =
  Closure (merge_env from_cakeProg_env_69 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Short «source_dce_free_vars_dec»);
              App Opapp
                [App Opapp [Var (Short «source_dce_delete_names»); Var (Short «v2»)];
                 App Opapp [Var (Short «source_dce_dec_binds»); Var (Short «v1»)]]]; Var (Short «v1»)])) -/
def source_dce_update_names_v : v :=
  Closure (merge_env from_cakeProg_env_69 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "source_dce_free_vars_dec"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_delete_names"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_dec_binds"))),
                      Ident («namespace».Short (implode (lit "v1")))]]],
          Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: from_cakeProg_env_70 = write «source_dce_update_names» source_dce_update_names_v from_cakeProg_env_69 -/
def from_cakeProg_env_70 : sem_env v :=
  write (implode (lit "source_dce_update_names")) source_dce_update_names_v from_cakeProg_env_69

/- HOL4: source_dce_pure_op_v =
  Closure (merge_env from_cakeProg_env_70 (merge_env from_flatProg_env_54 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Long «Ast» (Short «Arith»))) [Pvar «v5»; Pvar «v4»],
         Mat (Var (Short «v5»))
           [(Pcon (SOME (Long «Ast» (Short «Add»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Sub»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Mul»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v1»],
             App (Arith Not BoolT) [App Equality [Var (Short «v4»); Con (SOME (Long «Ast» (Short «Intt»))) []]]);
            (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v2»],
             App (Arith Not BoolT) [App Equality [Var (Short «v4»); Con (SOME (Long «Ast» (Short «Intt»))) []]]);
            (Pcon (SOME (Long «Ast» (Short «Neg»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «And»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Xor»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Or»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Not»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Fma»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v3»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindexarith»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindextest»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fromto»))) [Pvar «v9»; Pvar «v8»],
         App (Arith Not BoolT)
           [Log Andalso (App Equality [Var (Short «v9»); Con (SOME (Long «Ast» (Short «Intt»))) []])
              (App Equality [Var (Short «v8»); Con (SOME (Long «Ast» (Short «Chart»))) []])]);
        (Pcon (SOME (Long «Ast» (Short «Equality»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Polycompare»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ptreq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Test»))) [Pvar «v11»; Pvar «v10»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opapp»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opassign»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opref»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opderef»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8alloc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8length»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scaneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scanneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copystrstr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copystraw8»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8str»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8aw8»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecvec»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecarr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrvec»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrarr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Xoraw8str_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Implode»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Explode»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strlen»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strscaneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strscanneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strcat»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vfromlist»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vlength»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aalloc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocempty»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocfixed»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Asub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Alength»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub_unsafe»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Asub_unsafe»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Thunkop»))) [Pvar «v12»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Listappend»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Configgc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ffi»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Eval»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Env_id»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_dce_pure_op_v : v :=
  Closure (merge_env from_cakeProg_env_70 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v14"))
    (Mat (Ident («namespace».Short (implode (lit "v14"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                  [Pvar (implode (lit "v1"))],
                App (Arith ast.Not BoolT)
                  [App Equality
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                          []]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                  [Pvar (implode (lit "v2"))],
                App (Arith ast.Not BoolT)
                  [App Equality
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                          []]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
                  [Pvar (implode (lit "v3"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          App (Arith ast.Not BoolT)
            [Log Andalso
                (App Equality
                  [Ident («namespace».Short (implode (lit "v9"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) []])
                (App Equality
                  [Ident («namespace».Short (implode (lit "v8"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart")))))
                      []])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
            [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v12"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_71 = write «source_dce_pure_op» source_dce_pure_op_v from_cakeProg_env_70 -/
def from_cakeProg_env_71 : sem_env v :=
  write (implode (lit "source_dce_pure_op")) source_dce_pure_op_v from_cakeProg_env_70

/- HOL4: source_dce_alloc_op_v =
  Closure (merge_env from_cakeProg_env_71 (merge_env from_flatProg_env_54 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «Ast» (Short «Arith»))) [Pvar «v2»; Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindexarith»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindextest»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fromto»))) [Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Equality»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Polycompare»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ptreq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Test»))) [Pvar «v8»; Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opapp»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opassign»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opref»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Opderef»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8alloc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8length»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scaneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scanneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copystrstr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copystraw8»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8str»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8aw8»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecvec»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecarr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrvec»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrarr»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Xoraw8str_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Implode»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Explode»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strlen»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strscaneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strscanneq»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strcat»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vfromlist»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vlength»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aalloc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocempty»))) [],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocfixed»))) [],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Asub»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Alength»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub_unsafe»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Asub_unsafe»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit_unsafe»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Thunkop»))) [Pvar «v11»],
         Mat (Var (Short «v11»))
           [(Pcon (SOME (Long «Ast» (Short «Allocthunk»))) [Pvar «v9»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Updatethunk»))) [Pvar «v10»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Forcethunk»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «Ast» (Short «Listappend»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Configgc»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ffi»))) [Pvar «v12»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Eval»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Env_id»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_dce_alloc_op_v : v :=
  Closure (merge_env from_cakeProg_env_71 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed"))))) [],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
            [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v11"))],
          Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Allocthunk")))))
                  [Pvar (implode (lit "v9"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Updatethunk")))))
                  [Pvar (implode (lit "v10"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk"))))) [],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v12"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_72 = write «source_dce_alloc_op» source_dce_alloc_op_v from_cakeProg_env_71 -/
def from_cakeProg_env_72 : sem_env v :=
  write (implode (lit "source_dce_alloc_op")) source_dce_alloc_op_v from_cakeProg_env_71

/- HOL4: source_dce_dest_int_lit_v =
  Recclosure (merge_env from_cakeProg_env_72 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_dest_int_lit»,«v39»,
      Mat (Var (Short «v39»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v10»],
          Mat (Var (Short «v10»))
            [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v4»],Con (SOME (Short «Some»)) [Var (Short «v4»)]);
             (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v5»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v6»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v9»],Con (SOME (Short «None»)) [])]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v32»; Pvar «v31»],
          App Opapp [Var (Short «source_dce_dest_int_lit»); Var (Short «v32»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v34»; Pvar «v33»],
          App Opapp [Var (Short «source_dce_dest_int_lit»); Var (Short «v34»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v36»; Pvar «v35»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v38»; Pvar «v37»],Con (SOME (Short «None»)) [])])]
    «source_dce_dest_int_lit» -/
def source_dce_dest_int_lit_v : v :=
  Recclosure (merge_env from_cakeProg_env_72 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_dest_int_lit"), implode (lit "v39"),
        Mat (Ident («namespace».Short (implode (lit "v39"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v10"))],
              Mat (Ident («namespace».Short (implode (lit "v10"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                      [Pvar (implode (lit "v4"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                      [Pvar (implode (lit "v5"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                      [Pvar (implode (lit "v6"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                      [Pvar (implode (lit "v7"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                      [Pvar (implode (lit "v8"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                      [Pvar (implode (lit "v9"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v13"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_dest_int_lit"))),
                  Ident («namespace».Short (implode (lit "v32")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_dest_int_lit"))),
                  Ident («namespace».Short (implode (lit "v34")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "None")))) [])])]
    (implode (lit "source_dce_dest_int_lit"))

/- HOL4: from_cakeProg_env_73 = write «source_dce_dest_int_lit» source_dce_dest_int_lit_v from_cakeProg_env_72 -/
def from_cakeProg_env_73 : sem_env v :=
  write (implode (lit "source_dce_dest_int_lit")) source_dce_dest_int_lit_v from_cakeProg_env_72

/- HOL4: source_dce_alloc_app_v =
  Closure (merge_env from_cakeProg_env_73 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Fun «v4»
       (Log Orelse (App Opapp [Var (Short «source_dce_alloc_op»); Var (Short «v5»)])
          (Log Andalso
             (Log Orelse (App Equality [Var (Short «v5»); Con (SOME (Long «Ast» (Short «Aalloc»))) []])
                (App Equality [Var (Short «v5»); Con (SOME (Long «Ast» (Short «Aw8alloc»))) []]))
             (Mat (Var (Short «v4»))
                [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                  Mat (App Opapp [Var (Short «source_dce_dest_int_lit»); Var (Short «v3»)])
                    [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                     (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                      App (Test (Compare Leq) IntT) [Lit (IntLit 0); Var (Short «v1»)])])])))) -/
def source_dce_alloc_app_v : v :=
  Closure (merge_env from_cakeProg_env_73 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Log Orelse
        (App Opapp
          [Ident («namespace».Short (implode (lit "source_dce_alloc_op"))),
            Ident («namespace».Short (implode (lit "v5")))])
        (Log Andalso
          (Log Orelse
            (App Equality
              [Ident («namespace».Short (implode (lit "v5"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) []])
            (App Equality
              [Ident («namespace».Short (implode (lit "v5"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) []]))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_dest_int_lit"))),
                      Ident («namespace».Short (implode (lit "v3")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      App (Test (Compare Leq) IntT)
                        [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v1")))])])]))))

/- HOL4: from_cakeProg_env_74 = write «source_dce_alloc_app» source_dce_alloc_app_v from_cakeProg_env_73 -/
def from_cakeProg_env_74 : sem_env v :=
  write (implode (lit "source_dce_alloc_app")) source_dce_alloc_app_v from_cakeProg_env_73

/- HOL4: source_dce_total_pat_list_v =
  Recclosure (merge_env from_cakeProg_env_74 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_total_pat»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v5»))
            [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «source_dce_total_pat_list»); Var (Short «v4»)]);
             (Pcon (SOME (Short «Some»)) [Pvar «v3»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
          App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v8»)]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
          App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v10»)])]);
     («source_dce_total_pat_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_total_pat_list»); Var (Short «v1»)]))])] «source_dce_total_pat_list» -/
def source_dce_total_pat_list_v : v :=
  Recclosure (merge_env from_cakeProg_env_74 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_total_pat"), implode (lit "v11"),
        Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_total_pat_list"))),
                        Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                    App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v6"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                  Ident («namespace».Short (implode (lit "v10")))])]),
      (implode (lit "source_dce_total_pat_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_total_pat_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_total_pat_list"))

/- HOL4: source_dce_total_pat_v =
  Recclosure (merge_env from_cakeProg_env_74 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_total_pat»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v5»))
            [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «source_dce_total_pat_list»); Var (Short «v4»)]);
             (Pcon (SOME (Short «Some»)) [Pvar «v3»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
          App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v8»)]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
          App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v10»)])]);
     («source_dce_total_pat_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_total_pat_list»); Var (Short «v1»)]))])] «source_dce_total_pat» -/
def source_dce_total_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_74 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_total_pat"), implode (lit "v11"),
        Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_total_pat_list"))),
                        Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                    App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v6"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                  Ident («namespace».Short (implode (lit "v10")))])]),
      (implode (lit "source_dce_total_pat_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_total_pat_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_total_pat"))

/- HOL4: from_cakeProg_env_75 =
  write «source_dce_total_pat» source_dce_total_pat_v
    (write «source_dce_total_pat_list» source_dce_total_pat_list_v from_cakeProg_env_74) -/
def from_cakeProg_env_75 : sem_env v :=
  write (implode (lit "source_dce_total_pat")) source_dce_total_pat_v
    (write (implode (lit "source_dce_total_pat_list")) source_dce_total_pat_list_v from_cakeProg_env_74)

/- HOL4: source_dce_pure_exp_list_v =
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_pure_exp»,«v33»,
      Mat (Var (Short «v33»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v3»)]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
          App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v5»)]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
          Log Andalso
            (Log Orelse (App Opapp [Var (Short «source_dce_pure_op»); Var (Short «v11»)])
               (App Opapp [App Opapp [Var (Short «source_dce_alloc_app»); Var (Short «v11»)]; Var (Short «v10»)]))
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v10»)]));
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v13»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v12»)]));
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v17»)])
               (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v16»)]))
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v15»)]));
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v19»)])
               (App Opapp
                  [App Opapp [Var (Long «List» (Short «exists»)); Var (Short «source_dce_total_pat»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v18»)]]))
            (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v18»)]));
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v21»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v20»)]));
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v23»)]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v26»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v28»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_pure_exp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v1»)]))]);
     («source_dce_pure_exp_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v1»)])
                (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v3»)]))])])] «source_dce_pure_exp_list» -/
def source_dce_pure_exp_list_v : v :=
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_pure_exp"), implode (lit "v33"),
        Mat (Ident («namespace».Short (implode (lit "v33"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Log Andalso
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_op"))),
                      Ident («namespace».Short (implode (lit "v11")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_alloc_app"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      Ident («namespace».Short (implode (lit "v10")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v10")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v17")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v16")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v15")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "exists")))),
                          Ident («namespace».Short (implode (lit "source_dce_total_pat")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "fst")))],
                          Ident («namespace».Short (implode (lit "v18")))]]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                    Ident («namespace».Short (implode (lit "v18")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v21")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v20")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v23")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v26")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v28")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_pure_exp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))]),
      (implode (lit "source_dce_pure_exp_pes"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Log Andalso
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                          Ident («namespace».Short (implode (lit "v1")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                          Ident («namespace».Short (implode (lit "v3")))]))])])]
    (implode (lit "source_dce_pure_exp_list"))

/- HOL4: source_dce_pure_exp_pes_v =
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_pure_exp»,«v33»,
      Mat (Var (Short «v33»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v3»)]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
          App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v5»)]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
          Log Andalso
            (Log Orelse (App Opapp [Var (Short «source_dce_pure_op»); Var (Short «v11»)])
               (App Opapp [App Opapp [Var (Short «source_dce_alloc_app»); Var (Short «v11»)]; Var (Short «v10»)]))
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v10»)]));
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v13»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v12»)]));
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v17»)])
               (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v16»)]))
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v15»)]));
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v19»)])
               (App Opapp
                  [App Opapp [Var (Long «List» (Short «exists»)); Var (Short «source_dce_total_pat»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v18»)]]))
            (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v18»)]));
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v21»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v20»)]));
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v23»)]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v26»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v28»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_pure_exp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v1»)]))]);
     («source_dce_pure_exp_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v1»)])
                (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v3»)]))])])] «source_dce_pure_exp_pes» -/
def source_dce_pure_exp_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_pure_exp"), implode (lit "v33"),
        Mat (Ident («namespace».Short (implode (lit "v33"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Log Andalso
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_op"))),
                      Ident («namespace».Short (implode (lit "v11")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_alloc_app"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      Ident («namespace».Short (implode (lit "v10")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v10")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v17")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v16")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v15")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "exists")))),
                          Ident («namespace».Short (implode (lit "source_dce_total_pat")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "fst")))],
                          Ident («namespace».Short (implode (lit "v18")))]]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                    Ident («namespace».Short (implode (lit "v18")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v21")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v20")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v23")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v26")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v28")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_pure_exp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))]),
      (implode (lit "source_dce_pure_exp_pes"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Log Andalso
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                          Ident («namespace».Short (implode (lit "v1")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                          Ident («namespace».Short (implode (lit "v3")))]))])])]
    (implode (lit "source_dce_pure_exp_pes"))

/- HOL4: source_dce_pure_exp_v =
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_pure_exp»,«v33»,
      Mat (Var (Short «v33»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v3»)]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
          App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v5»)]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
          Log Andalso
            (Log Orelse (App Opapp [Var (Short «source_dce_pure_op»); Var (Short «v11»)])
               (App Opapp [App Opapp [Var (Short «source_dce_alloc_app»); Var (Short «v11»)]; Var (Short «v10»)]))
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v10»)]));
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v13»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v12»)]));
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v17»)])
               (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v16»)]))
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v15»)]));
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v19»)])
               (App Opapp
                  [App Opapp [Var (Long «List» (Short «exists»)); Var (Short «source_dce_total_pat»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v18»)]]))
            (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v18»)]));
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v21»)])
            (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v20»)]));
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v23»)]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v26»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
          App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v28»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_pure_exp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_pure_exp_list»); Var (Short «v1»)]))]);
     («source_dce_pure_exp_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v1»)])
                (App Opapp [Var (Short «source_dce_pure_exp_pes»); Var (Short «v3»)]))])])] «source_dce_pure_exp» -/
def source_dce_pure_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_75 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_pure_exp"), implode (lit "v33"),
        Mat (Ident («namespace».Short (implode (lit "v33"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Log Andalso
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_op"))),
                      Ident («namespace».Short (implode (lit "v11")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_alloc_app"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      Ident («namespace».Short (implode (lit "v10")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v10")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v12")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v17")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v16")))]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v15")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Log Andalso
                (Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "exists")))),
                          Ident («namespace».Short (implode (lit "source_dce_total_pat")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "fst")))],
                          Ident («namespace».Short (implode (lit "v18")))]]))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                    Ident («namespace».Short (implode (lit "v18")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v21")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v20")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v23")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v26")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                  Ident («namespace».Short (implode (lit "v28")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_pure_exp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp_list"))),
                    Ident («namespace».Short (implode (lit "v1")))]))]),
      (implode (lit "source_dce_pure_exp_pes"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Log Andalso
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                          Ident («namespace».Short (implode (lit "v1")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_pure_exp_pes"))),
                          Ident («namespace».Short (implode (lit "v3")))]))])])]
    (implode (lit "source_dce_pure_exp"))

/- HOL4: from_cakeProg_env_76 =
  write «source_dce_pure_exp» source_dce_pure_exp_v
    (write «source_dce_pure_exp_list» source_dce_pure_exp_list_v
       (write «source_dce_pure_exp_pes» source_dce_pure_exp_pes_v from_cakeProg_env_75)) -/
def from_cakeProg_env_76 : sem_env v :=
  write (implode (lit "source_dce_pure_exp")) source_dce_pure_exp_v
    (write (implode (lit "source_dce_pure_exp_list")) source_dce_pure_exp_list_v
      (write (implode (lit "source_dce_pure_exp_pes")) source_dce_pure_exp_pes_v from_cakeProg_env_75))

/- HOL4: source_dce_can_remove_v =
  Closure (merge_env from_cakeProg_env_76 (merge_env from_flatProg_env_54 init_env)) «v28»
    (Fun «v29»
       (Mat (Var (Short «v29»))
          [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
            Log Andalso
              (Log Andalso (App Opapp [Var (Short «source_dce_pure_exp»); Var (Short «v2»)])
                 (App Opapp [Var (Short «source_dce_total_pat»); Var (Short «v3»)]))
              (App Opapp
                 [App Opapp
                    [Var (Long «List» (Short «all»));
                     Fun «v1»
                       (App (Arith Not BoolT)
                          [App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v28»)]; Var (Short «v1»)]])];
                  App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v3»)]]));
           (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v11»; Pvar «v10»],
            App Opapp
              [App Opapp
                 [Var (Long «List» (Short «all»));
                  Fun «v9»
                    (Mat (Var (Short «v9»))
                       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                             App (Arith Not BoolT)
                               [App Opapp
                                  [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v28»)]; Var (Short «v8»)]])])])];
               Var (Short «v10»)]);
           (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v13»; Pvar «v12»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v22»; Pvar «v21»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v24»; Pvar «v23»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v25»],
            App (Arith Not BoolT)
              [App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v28»)]; Var (Short «v25»)]]);
           (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v27»; Pvar «v26»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def source_dce_can_remove_v : v :=
  Closure (merge_env from_cakeProg_env_76 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v28"))
    (Fun (implode (lit "v29"))
      (Mat (Ident («namespace».Short (implode (lit "v29"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_pure_exp"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_total_pat"))),
                    Ident («namespace».Short (implode (lit "v3")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                      Fun (implode (lit "v1"))
                        (App (Arith ast.Not BoolT)
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                                    Ident («namespace».Short (implode (lit "v28")))],
                                Ident («namespace».Short (implode (lit "v1")))]])],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v3")))]])),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                    Fun (implode (lit "v9"))
                      (Mat (Ident («namespace».Short (implode (lit "v9"))))
                        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  App (Arith ast.Not BoolT)
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                                              Ident («namespace».Short (implode (lit "v28")))],
                                          Ident («namespace».Short (implode (lit "v8")))]])])])],
                Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
              [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                Pvar (implode (lit "v14"))],
            App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
              [Pvar (implode (lit "v25"))],
            App (Arith ast.Not BoolT)
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                        Ident («namespace».Short (implode (lit "v28")))],
                    Ident («namespace».Short (implode (lit "v25")))]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
              [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_cakeProg_env_77 = write «source_dce_can_remove» source_dce_can_remove_v from_cakeProg_env_76 -/
def from_cakeProg_env_77 : sem_env v :=
  write (implode (lit "source_dce_can_remove")) source_dce_can_remove_v from_cakeProg_env_76

/- HOL4: source_dce_prune_pat_list_v =
  Recclosure (merge_env from_cakeProg_env_77 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_prune_pat»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Long «Ast» (Short «Pany»))) []);
            (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
             If (App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v10»)]; Var (Short «v1»)])
               (Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v1»)]) (Con (SOME (Long «Ast» (Short «Pany»))) []));
            (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
             Con (SOME (Long «Ast» (Short «Plit»))) [Var (Short «v2»)]);
            (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Long «Ast» (Short «Pcon»)))
               [Var (Short «v4»);
                App Opapp [App Opapp [Var (Short «source_dce_prune_pat_list»); Var (Short «v10»)]; Var (Short «v3»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Pref»)))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v5»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
             If (App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v10»)]; Var (Short «v6»)])
               (Con (SOME (Long «Ast» (Short «Pas»)))
                  [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v7»)];
                   Var (Short «v6»)])
               (App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v7»)]));
            (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Ptannot»)))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v9»)];
                Var (Short «v8»)])]));
     («source_dce_prune_pat_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «source_dce_prune_pat_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «source_dce_prune_pat_list» -/
def source_dce_prune_pat_list_v : v :=
  Recclosure (merge_env from_cakeProg_env_77 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_prune_pat"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                    [Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat_list"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v5")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                              Ident («namespace».Short (implode (lit "v10")))],
                          Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v9")))],
                    Ident («namespace».Short (implode (lit "v8")))])])),
      (implode (lit "source_dce_prune_pat_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "source_dce_prune_pat_list"))

/- HOL4: source_dce_prune_pat_v =
  Recclosure (merge_env from_cakeProg_env_77 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_prune_pat»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Long «Ast» (Short «Pany»))) []);
            (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
             If (App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v10»)]; Var (Short «v1»)])
               (Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v1»)]) (Con (SOME (Long «Ast» (Short «Pany»))) []));
            (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
             Con (SOME (Long «Ast» (Short «Plit»))) [Var (Short «v2»)]);
            (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Long «Ast» (Short «Pcon»)))
               [Var (Short «v4»);
                App Opapp [App Opapp [Var (Short «source_dce_prune_pat_list»); Var (Short «v10»)]; Var (Short «v3»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
             Con (SOME (Long «Ast» (Short «Pref»)))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v5»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
             If (App Opapp [App Opapp [Var (Short «source_dce_is_used»); Var (Short «v10»)]; Var (Short «v6»)])
               (Con (SOME (Long «Ast» (Short «Pas»)))
                  [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v7»)];
                   Var (Short «v6»)])
               (App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v7»)]));
            (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
             Con (SOME (Long «Ast» (Short «Ptannot»)))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v10»)]; Var (Short «v9»)];
                Var (Short «v8»)])]));
     («source_dce_prune_pat_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «source_dce_prune_pat_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «source_dce_prune_pat» -/
def source_dce_prune_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_77 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_prune_pat"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                    [Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat_list"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v5")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_is_used"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                              Ident («namespace».Short (implode (lit "v10")))],
                          Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v9")))],
                    Ident («namespace».Short (implode (lit "v8")))])])),
      (implode (lit "source_dce_prune_pat_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_dce_prune_pat_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "source_dce_prune_pat"))

/- HOL4: from_cakeProg_env_78 =
  write «source_dce_prune_pat» source_dce_prune_pat_v
    (write «source_dce_prune_pat_list» source_dce_prune_pat_list_v from_cakeProg_env_77) -/
def from_cakeProg_env_78 : sem_env v :=
  write (implode (lit "source_dce_prune_pat")) source_dce_prune_pat_v
    (write (implode (lit "source_dce_prune_pat_list")) source_dce_prune_pat_list_v from_cakeProg_env_77)

/- HOL4: source_dce_prune_dec_v =
  Closure (merge_env from_cakeProg_env_78 (merge_env from_flatProg_env_54 init_env)) «v22»
    (Fun «v23»
       (Mat (Var (Short «v23»))
          [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «Ast» (Short «Dlet»)))
              [Var (Short «v3»);
               App Opapp [App Opapp [Var (Short «source_dce_prune_pat»); Var (Short «v22»)]; Var (Short «v2»)];
               Var (Short «v1»)]);
           (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
            Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]);
           (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
            Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]);
           (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
            Con (SOME (Long «Ast» (Short «Dtabbrev»)))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]);
           (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
            Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]);
           (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
            Con (SOME (Long «Ast» (Short «Dmod»))) [Var (Short «v16»); Var (Short «v15»)]);
           (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
            Con (SOME (Long «Ast» (Short «Dlocal»))) [Var (Short «v18»); Var (Short «v17»)]);
           (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
            Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v19»)]);
           (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
            Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v21»); Var (Short «v20»)])])) -/
def source_dce_prune_dec_v : v :=
  Closure (merge_env from_cakeProg_env_78 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v22"))
    (Fun (implode (lit "v23"))
      (Mat (Ident («namespace».Short (implode (lit "v23"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_dce_prune_pat"))),
                        Ident («namespace».Short (implode (lit "v22")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Ident («namespace».Short (implode (lit "v18"))), Ident («namespace».Short (implode (lit "v17")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
              [Pvar (implode (lit "v19"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
              [Ident («namespace».Short (implode (lit "v19")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
              [Ident («namespace».Short (implode (lit "v21"))), Ident («namespace».Short (implode (lit "v20")))])]))

/- HOL4: from_cakeProg_env_79 = write «source_dce_prune_dec» source_dce_prune_dec_v from_cakeProg_env_78 -/
def from_cakeProg_env_79 : sem_env v :=
  write (implode (lit "source_dce_prune_dec")) source_dce_prune_dec_v from_cakeProg_env_78

/- HOL4: source_dce_strip_mod_v =
  Closure (merge_env from_cakeProg_env_79 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Short «source_dce_lookup_mod»); Var (Short «v1»)]; Var (Short «v3»)])])) -/
def source_dce_strip_mod_v : v :=
  Closure (merge_env from_cakeProg_env_79 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_lookup_mod"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v3")))])]))

/- HOL4: from_cakeProg_env_80 = write «source_dce_strip_mod» source_dce_strip_mod_v from_cakeProg_env_79 -/
def from_cakeProg_env_80 : sem_env v :=
  write (implode (lit "source_dce_strip_mod")) source_dce_strip_mod_v from_cakeProg_env_79

/- HOL4: source_dce_dce_dec_v =
  Recclosure (merge_env from_cakeProg_env_80 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_dce_decs»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v10»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v10»)]; Var (Short «v7»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp [App Opapp [Var (Short «source_dce_dce_dec»); Var (Short «v4»)]; Var (Short «v8»)])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE
                             [App Opapp [App Opapp [Var (Short «misc_smartappend»); Var (Short «v2»)]; Var (Short «v5»)];
                              Var (Short «v1»)])]))]))]));
     («source_dce_dce_dec»,«v33»,
      Fun «v34»
        (Mat (Var (Short «v34»))
           [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dlet»)))
                              [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                     [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                        [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dexn»)))
                              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v20»; Pvar «v19»],
             Let (SOME «v18»)
               (App Opapp
                  [App Opapp
                     [Var (Short «source_dce_dce_decs»);
                      App Opapp [App Opapp [Var (Short «source_dce_strip_mod»); Var (Short «v20»)]; Var (Short «v33»)]];
                   Var (Short «v19»)])
               (Mat (Var (Short «v18»))
                  [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                    Let (SOME «v15») (App Opapp [Var (Short «append»); Var (Short «v17»)])
                      (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v15»)])
                         (Con NONE
                            [Con (SOME (Short «List»))
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Dmod»)))
                                     [Var (Short «v20»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                             Var (Short «v33»)])
                         (Con NONE
                            [Con (SOME (Short «List»))
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Dmod»))) [Var (Short «v20»); Var (Short «v15»)];
                                   Con (SOME (Short «[]»)) []]];
                             App Opapp
                               [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v33»)]; Var (Short «v16»)]])))]));
            (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v29»; Pvar «v28»],
             Let (SOME «v27»)
               (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v33»)]; Var (Short «v28»)])
               (Mat (Var (Short «v27»))
                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                    Let (SOME «v24»)
                      (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v25»)]; Var (Short «v29»)])
                      (Mat (Var (Short «v24»))
                         [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                           Let (SOME «v21») (App Opapp [Var (Short «append»); Var (Short «v23»)])
                             (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v21»)])
                                (Con NONE [Var (Short «v26»); Var (Short «v25»)])
                                (Con NONE
                                   [Con (SOME (Short «List»))
                                      [Con (SOME (Short «::»))
                                         [Con (SOME (Long «Ast» (Short «Dlocal»)))
                                            [Var (Short «v21»); App Opapp [Var (Short «append»); Var (Short «v26»)]];
                                          Con (SOME (Short «[]»)) []]];
                                    App Opapp
                                      [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v33»)];
                                       Var (Short «v22»)]])))]))]));
            (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v30»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v32»; Pvar «v31»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]]]))]))]
    «source_dce_dce_dec» -/
def source_dce_dce_dec_v : v :=
  Recclosure (merge_env from_cakeProg_env_80 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_dce_decs"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Nil")))) [],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Let (some (implode (lit "v6")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_dce_dec"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))]))])),
      (implode (lit "source_dce_dce_dec"), implode (lit "v33"),
        Fun (implode (lit "v34"))
          (Mat (Ident («namespace».Short (implode (lit "v34"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                        [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dlet")))))
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dletrec")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v4")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v4")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v6")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtype")))))
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                            [Ident («namespace».Short (implode (lit "v7"))),
                              Ident («namespace».Short (implode (lit "v6")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                    Pvar (implode (lit "v8"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10"))),
                          Ident («namespace».Short (implode (lit "v9"))),
                          Ident («namespace».Short (implode (lit "v8")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtabbrev")))))
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v9"))),
                                      Ident («namespace».Short (implode (lit "v8")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v9"))),
                              Ident («namespace».Short (implode (lit "v8")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dexn")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13"))),
                                      Ident («namespace».Short (implode (lit "v12")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v13"))),
                              Ident («namespace».Short (implode (lit "v12")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Let (some (implode (lit "v18")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_strip_mod"))),
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v18"))))
                    [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                        Let (some (implode (lit "v15")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "append"))),
                              Ident («namespace».Short (implode (lit "v17")))])
                          (ast.If
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                                Ident («namespace».Short (implode (lit "v15")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "List"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Dmod")))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Ident («namespace».Short (implode (lit "v33")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "List"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Dmod")))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                        Ident («namespace».Short (implode (lit "v33")))],
                                    Ident («namespace».Short (implode (lit "v16")))]])))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Let (some (implode (lit "v27")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Ident («namespace».Short (implode (lit "v28")))])
                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        Let (some (implode (lit "v24")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v29")))])
                          (Mat (Ident («namespace».Short (implode (lit "v24"))))
                            [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                Let (some (implode (lit "v21")))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "append"))),
                                      Ident («namespace».Short (implode (lit "v23")))])
                                  (ast.If
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "null")))),
                                        Ident («namespace».Short (implode (lit "v21")))])
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "v26"))),
                                        Ident («namespace».Short (implode (lit "v25")))])
                                    (Con none
                                      [Con (some («namespace».Short (implode (lit "List"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Dlocal")))))
                                                  [Ident («namespace».Short (implode (lit "v21"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "append"))),
                                                        Ident («namespace».Short (implode (lit "v26")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                                Ident («namespace».Short (implode (lit "v33")))],
                                            Ident («namespace».Short (implode (lit "v22")))]])))]))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                  [Pvar (implode (lit "v30"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                        [Ident («namespace».Short (implode (lit "v30")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Denv")))))
                                    [Ident («namespace».Short (implode (lit "v30")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                            [Ident («namespace».Short (implode (lit "v30")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                        [Ident («namespace».Short (implode (lit "v32"))),
                          Ident («namespace».Short (implode (lit "v31")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dopen")))))
                                    [Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v31")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                            [Ident («namespace».Short (implode (lit "v32"))),
                              Ident («namespace».Short (implode (lit "v31")))]]]))]))]
    (implode (lit "source_dce_dce_dec"))

/- HOL4: source_dce_dce_decs_v =
  Recclosure (merge_env from_cakeProg_env_80 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_dce_decs»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v10»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v10»)]; Var (Short «v7»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp [App Opapp [Var (Short «source_dce_dce_dec»); Var (Short «v4»)]; Var (Short «v8»)])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE
                             [App Opapp [App Opapp [Var (Short «misc_smartappend»); Var (Short «v2»)]; Var (Short «v5»)];
                              Var (Short «v1»)])]))]))]));
     («source_dce_dce_dec»,«v33»,
      Fun «v34»
        (Mat (Var (Short «v34»))
           [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dlet»)))
                              [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                     [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                        [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dexn»)))
                              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v20»; Pvar «v19»],
             Let (SOME «v18»)
               (App Opapp
                  [App Opapp
                     [Var (Short «source_dce_dce_decs»);
                      App Opapp [App Opapp [Var (Short «source_dce_strip_mod»); Var (Short «v20»)]; Var (Short «v33»)]];
                   Var (Short «v19»)])
               (Mat (Var (Short «v18»))
                  [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                    Let (SOME «v15») (App Opapp [Var (Short «append»); Var (Short «v17»)])
                      (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v15»)])
                         (Con NONE
                            [Con (SOME (Short «List»))
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Dmod»)))
                                     [Var (Short «v20»); Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]];
                             Var (Short «v33»)])
                         (Con NONE
                            [Con (SOME (Short «List»))
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Dmod»))) [Var (Short «v20»); Var (Short «v15»)];
                                   Con (SOME (Short «[]»)) []]];
                             App Opapp
                               [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v33»)]; Var (Short «v16»)]])))]));
            (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v29»; Pvar «v28»],
             Let (SOME «v27»)
               (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v33»)]; Var (Short «v28»)])
               (Mat (Var (Short «v27»))
                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                    Let (SOME «v24»)
                      (App Opapp [App Opapp [Var (Short «source_dce_dce_decs»); Var (Short «v25»)]; Var (Short «v29»)])
                      (Mat (Var (Short «v24»))
                         [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                           Let (SOME «v21») (App Opapp [Var (Short «append»); Var (Short «v23»)])
                             (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v21»)])
                                (Con NONE [Var (Short «v26»); Var (Short «v25»)])
                                (Con NONE
                                   [Con (SOME (Short «List»))
                                      [Con (SOME (Short «::»))
                                         [Con (SOME (Long «Ast» (Short «Dlocal»)))
                                            [Var (Short «v21»); App Opapp [Var (Short «append»); Var (Short «v26»)]];
                                          Con (SOME (Short «[]»)) []]];
                                    App Opapp
                                      [App Opapp [Var (Short «source_dce_union_names»); Var (Short «v33»)];
                                       Var (Short «v22»)]])))]))]));
            (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v30»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]]; Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v30»)]]]));
            (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v32»; Pvar «v31»],
             If
               (App Opapp
                  [App Opapp [Var (Short «source_dce_can_remove»); Var (Short «v33»)];
                   Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]])
               (Con NONE [Con (SOME (Short «Nil»)) []; Var (Short «v33»)])
               (Con NONE
                  [Con (SOME (Short «List»))
                     [Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «source_dce_prune_dec»); Var (Short «v33»)];
                            Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]];
                         Con (SOME (Short «[]»)) []]];
                   App Opapp
                     [App Opapp [Var (Short «source_dce_update_names»); Var (Short «v33»)];
                      Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v32»); Var (Short «v31»)]]]))]))]
    «source_dce_dce_decs» -/
def source_dce_dce_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_80 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_dce_decs"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Nil")))) [],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Let (some (implode (lit "v6")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_dce_dec"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "misc_smartappend"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))]))])),
      (implode (lit "source_dce_dce_dec"), implode (lit "v33"),
        Fun (implode (lit "v34"))
          (Mat (Ident («namespace».Short (implode (lit "v34"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                        [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dlet")))))
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dletrec")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v4")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v4")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v6")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtype")))))
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                            [Ident («namespace».Short (implode (lit "v7"))),
                              Ident («namespace».Short (implode (lit "v6")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                    Pvar (implode (lit "v8"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10"))),
                          Ident («namespace».Short (implode (lit "v9"))),
                          Ident («namespace».Short (implode (lit "v8")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtabbrev")))))
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v9"))),
                                      Ident («namespace».Short (implode (lit "v8")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v9"))),
                              Ident («namespace».Short (implode (lit "v8")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dexn")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13"))),
                                      Ident («namespace».Short (implode (lit "v12")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v13"))),
                              Ident («namespace».Short (implode (lit "v12")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Let (some (implode (lit "v18")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_strip_mod"))),
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      Ident («namespace».Short (implode (lit "v19")))])
                  (Mat (Ident («namespace».Short (implode (lit "v18"))))
                    [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                        Let (some (implode (lit "v15")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "append"))),
                              Ident («namespace».Short (implode (lit "v17")))])
                          (ast.If
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                                Ident («namespace».Short (implode (lit "v15")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "List"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Dmod")))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Ident («namespace».Short (implode (lit "v33")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "List"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Dmod")))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                        Ident («namespace».Short (implode (lit "v33")))],
                                    Ident («namespace».Short (implode (lit "v16")))]])))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Let (some (implode (lit "v27")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Ident («namespace».Short (implode (lit "v28")))])
                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        Let (some (implode (lit "v24")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_dce_dce_decs"))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v29")))])
                          (Mat (Ident («namespace».Short (implode (lit "v24"))))
                            [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                Let (some (implode (lit "v21")))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "append"))),
                                      Ident («namespace».Short (implode (lit "v23")))])
                                  (ast.If
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "null")))),
                                        Ident («namespace».Short (implode (lit "v21")))])
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "v26"))),
                                        Ident («namespace».Short (implode (lit "v25")))])
                                    (Con none
                                      [Con (some («namespace».Short (implode (lit "List"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Dlocal")))))
                                                  [Ident («namespace».Short (implode (lit "v21"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "append"))),
                                                        Ident («namespace».Short (implode (lit "v26")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_dce_union_names"))),
                                                Ident («namespace».Short (implode (lit "v33")))],
                                            Ident («namespace».Short (implode (lit "v22")))]])))]))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                  [Pvar (implode (lit "v30"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                        [Ident («namespace».Short (implode (lit "v30")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Denv")))))
                                    [Ident («namespace».Short (implode (lit "v30")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                            [Ident («namespace».Short (implode (lit "v30")))]]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                ast.If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_dce_can_remove"))),
                          Ident («namespace».Short (implode (lit "v33")))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                        [Ident («namespace».Short (implode (lit "v32"))),
                          Ident («namespace».Short (implode (lit "v31")))]])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Nil")))) [],
                      Ident («namespace».Short (implode (lit "v33")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "List"))))
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_dce_prune_dec"))),
                                      Ident («namespace».Short (implode (lit "v33")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dopen")))))
                                    [Ident («namespace».Short (implode (lit "v32"))),
                                      Ident («namespace».Short (implode (lit "v31")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_dce_update_names"))),
                              Ident («namespace».Short (implode (lit "v33")))],
                          Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                            [Ident («namespace».Short (implode (lit "v32"))),
                              Ident («namespace».Short (implode (lit "v31")))]]]))]))]
    (implode (lit "source_dce_dce_decs"))

/- HOL4: from_cakeProg_env_81 =
  write «source_dce_dce_decs» source_dce_dce_decs_v
    (write «source_dce_dce_dec» source_dce_dce_dec_v from_cakeProg_env_80) -/
def from_cakeProg_env_81 : sem_env v :=
  write (implode (lit "source_dce_dce_decs")) source_dce_dce_decs_v
    (write (implode (lit "source_dce_dce_dec")) source_dce_dce_dec_v from_cakeProg_env_80)

/- HOL4: source_dce_has_denv_dec_v =
  Recclosure (merge_env from_cakeProg_env_81 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_has_denv_dec»,«v22»,
      Mat (Var (Short «v22»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v15»)]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
          Log Orelse (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v18»)])
            (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v17»)]));
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_has_denv_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «source_dce_has_denv_dec»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v1»)]))])] «source_dce_has_denv_dec» -/
def source_dce_has_denv_dec_v : v :=
  Recclosure (merge_env from_cakeProg_env_81 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_has_denv_dec"), implode (lit "v22"),
        Mat (Ident («namespace».Short (implode (lit "v22"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                  Pvar (implode (lit "v8"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v18")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v17")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v19"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_has_denv_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_dec"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_has_denv_dec"))

/- HOL4: source_dce_has_denv_decs_v =
  Recclosure (merge_env from_cakeProg_env_81 (merge_env from_flatProg_env_54 init_env))
    [(«source_dce_has_denv_dec»,«v22»,
      Mat (Var (Short «v22»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v15»)]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
          Log Orelse (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v18»)])
            (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v17»)]));
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
     («source_dce_has_denv_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «source_dce_has_denv_dec»); Var (Short «v2»)])
            (App Opapp [Var (Short «source_dce_has_denv_decs»); Var (Short «v1»)]))])] «source_dce_has_denv_decs» -/
def source_dce_has_denv_decs_v : v :=
  Recclosure (merge_env from_cakeProg_env_81 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_dce_has_denv_dec"), implode (lit "v22"),
        Mat (Ident («namespace».Short (implode (lit "v22"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                  Pvar (implode (lit "v8"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v18")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v17")))])),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [Pvar (implode (lit "v19"))],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
      (implode (lit "source_dce_has_denv_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_dec"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "source_dce_has_denv_decs"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "source_dce_has_denv_decs"))

/- HOL4: from_cakeProg_env_82 =
  write «source_dce_has_denv_dec» source_dce_has_denv_dec_v
    (write «source_dce_has_denv_decs» source_dce_has_denv_decs_v from_cakeProg_env_81) -/
def from_cakeProg_env_82 : sem_env v :=
  write (implode (lit "source_dce_has_denv_dec")) source_dce_has_denv_dec_v
    (write (implode (lit "source_dce_has_denv_decs")) source_dce_has_denv_decs_v from_cakeProg_env_81)

/- HOL4: source_lift_consts_delete_all_v =
  Recclosure (merge_env from_cakeProg_env_82 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_delete_all»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Long «Map» (Short «delete»));
                   App Opapp
                     [App Opapp [Var (Short «source_lift_consts_delete_all»); Var (Short «v1»)]; Var (Short «v4»)]];
                Var (Short «v2»)])]))] «source_lift_consts_delete_all» -/
def source_lift_consts_delete_all_v : v :=
  Recclosure (merge_env from_cakeProg_env_82 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_delete_all"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "delete")))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Ident («namespace».Short (implode (lit "v2")))])]))]
    (implode (lit "source_lift_consts_delete_all"))

/- HOL4: from_cakeProg_env_83 =
  write «source_lift_consts_delete_all» source_lift_consts_delete_all_v from_cakeProg_env_82 -/
def from_cakeProg_env_83 : sem_env v :=
  write (implode (lit "source_lift_consts_delete_all")) source_lift_consts_delete_all_v from_cakeProg_env_82

/- HOL4: source_lift_consts_bind_all_v =
  Recclosure (merge_env from_cakeProg_env_83 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_bind_all»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_bind_all»); Var (Short «v1»)];
                App Opapp
                  [App Opapp [Var (Short «fupdate»); Var (Short «v3»)]; Con NONE [Var (Short «v2»); Con NONE []]]])]))]
    «source_lift_consts_bind_all» -/
def source_lift_consts_bind_all_v : v :=
  Recclosure (merge_env from_cakeProg_env_83 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_bind_all"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fupdate"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con none [Ident («namespace».Short (implode (lit "v2"))), Con none []]]])]))]
    (implode (lit "source_lift_consts_bind_all"))

/- HOL4: from_cakeProg_env_84 = write «source_lift_consts_bind_all» source_lift_consts_bind_all_v from_cakeProg_env_83 -/
def from_cakeProg_env_84 : sem_env v :=
  write (implode (lit "source_lift_consts_bind_all")) source_lift_consts_bind_all_v from_cakeProg_env_83

/- HOL4: source_lift_consts_rename_var_v =
  Closure (merge_env from_cakeProg_env_84 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v2»],
            Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v2»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)])]);
           (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v4»; Pvar «v3»],
            Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v4»); Var (Short «v3»)])])) -/
def source_lift_consts_rename_var_v : v :=
  Closure (merge_env from_cakeProg_env_84 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
              [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Ident («namespace».Short (implode (lit "v2")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [Ident («namespace».Short (implode (lit "v1")))])]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))])]))

/- HOL4: from_cakeProg_env_85 =
  write «source_lift_consts_rename_var» source_lift_consts_rename_var_v from_cakeProg_env_84 -/
def from_cakeProg_env_85 : sem_env v :=
  write (implode (lit "source_lift_consts_rename_var")) source_lift_consts_rename_var_v from_cakeProg_env_84

/- HOL4: from_cakeprog_mlmap_disjoint_v =
  Closure (merge_env from_cakeProg_env_85 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp
             [Var (Long «Map» (Short «all»));
              Fun «v2»
                (Fun «v1»
                   (App Opapp
                      [Var (Short «option_is_none»);
                       App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v4»)]; Var (Short «v2»)]]))];
           Var (Short «v3»)])) -/
def from_cakeprog_mlmap_disjoint_v : v :=
  Closure (merge_env from_cakeProg_env_85 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "all")))),
              Fun (implode (lit "v2"))
                (Fun (implode (lit "v1"))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "option_is_none"))),
                      App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))]]))],
          Ident («namespace».Short (implode (lit "v3")))]))

/- HOL4: from_cakeProg_env_86 =
  write «from_cakeprog_mlmap_disjoint» from_cakeprog_mlmap_disjoint_v from_cakeProg_env_85 -/
def from_cakeProg_env_86 : sem_env v :=
  write (implode (lit "from_cakeprog_mlmap_disjoint")) from_cakeprog_mlmap_disjoint_v from_cakeProg_env_85

/- HOL4: from_cakeProg_env_87 = write_cons «Lift» (4,TypeStamp «Lift» 160 0) from_cakeProg_env_86 -/
def from_cakeProg_env_87 : sem_env v :=
  write_cons (implode (lit "Lift")) (4, TypeStamp (implode (lit "Lift")) 160 0) from_cakeProg_env_86

/- HOL4: from_cakeProg_env_88 =
  write_cons «Liftfunctions» (0,TypeStamp «Liftfunctions» 161 2)
    (write_cons «Liftvalues» (0,TypeStamp «Liftvalues» 161 1)
       (write_cons «Keepvalue» (0,TypeStamp «Keepvalue» 161 0) from_cakeProg_env_87)) -/
def from_cakeProg_env_88 : sem_env v :=
  write_cons (implode (lit "Liftfunctions")) (0, TypeStamp (implode (lit "Liftfunctions")) 161 2)
    (write_cons (implode (lit "Liftvalues")) (0, TypeStamp (implode (lit "Liftvalues")) 161 1)
      (write_cons (implode (lit "Keepvalue")) (0, TypeStamp (implode (lit "Keepvalue")) 161 0) from_cakeProg_env_87))

/- HOL4: source_lift_consts_is_fun_v =
  Closure (merge_env from_cakeProg_env_88 (merge_env from_flatProg_env_54 init_env)) «v33»
    (Mat (Var (Short «v33»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_lift_consts_is_fun_v : v :=
  Closure (merge_env from_cakeProg_env_88 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v33"))
    (Mat (Ident («namespace».Short (implode (lit "v33"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_89 = write «source_lift_consts_is_fun» source_lift_consts_is_fun_v from_cakeProg_env_88 -/
def from_cakeProg_env_89 : sem_env v :=
  write (implode (lit "source_lift_consts_is_fun")) source_lift_consts_is_fun_v from_cakeProg_env_88

/- HOL4: integer_int_exp_v =
  Recclosure (merge_env from_cakeProg_env_89 (merge_env from_flatProg_env_54 init_env))
    [(«integer_int_exp»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Lit (IntLit 1))
           (App (Arith Mul IntT)
              [Var (Short «v1»);
               App Opapp
                 [App Opapp [Var (Short «integer_int_exp»); Var (Short «v1»)];
                  App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]]])))] «integer_int_exp» -/
def integer_int_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_89 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "integer_int_exp"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 0))])
            (ast.Lit (IntLit (int_of_num 1)))
            (App (Arith ast.Mul IntT)
              [Ident («namespace».Short (implode (lit "v1"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "integer_int_exp"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 1))]]])))]
    (implode (lit "integer_int_exp"))

/- HOL4: from_cakeProg_env_90 = write «integer_int_exp» integer_int_exp_v from_cakeProg_env_89 -/
def from_cakeProg_env_90 : sem_env v :=
  write (implode (lit "integer_int_exp")) integer_int_exp_v from_cakeProg_env_89

/- HOL4: source_lift_consts_is_trivial_v =
  Closure (merge_env from_cakeProg_env_90 (merge_env from_flatProg_env_54 init_env)) «v39»
    (Mat (Var (Short «v39»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v10»],
         Mat (Var (Short «v10»))
           [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v4»],
             Log Andalso
               (App (Test (Compare Lt) IntT)
                  [App Opapp [App Opapp [Var (Short «integer_int_exp»); Lit (IntLit (-2))]; Lit (IntLit 31)];
                   Var (Short «v4»)])
               (App (Test (Compare Lt) IntT)
                  [Var (Short «v4»);
                   App Opapp [App Opapp [Var (Short «integer_int_exp»); Lit (IntLit 2)]; Lit (IntLit 31)]]));
            (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v5»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v6»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v7»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v8»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v9»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v12»; Pvar «v11»],
         App Opapp [Var (Long «List» (Short «null»)); Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v15»; Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v17»; Pvar «v16»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v25»; Pvar «v24»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v30»; Pvar «v29»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v32»; Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v34»; Pvar «v33»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v36»; Pvar «v35»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v38»; Pvar «v37»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_lift_consts_is_trivial_v : v :=
  Closure (merge_env from_cakeProg_env_90 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v39"))
    (Mat (Ident («namespace».Short (implode (lit "v39"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v10"))],
          Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                  [Pvar (implode (lit "v4"))],
                Log Andalso
                  (App (Test (Compare Lt) IntT)
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "integer_int_exp"))),
                              ast.Lit (IntLit (-int_of_num 2))],
                          ast.Lit (IntLit (int_of_num 31))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v4"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "integer_int_exp"))),
                              ast.Lit (IntLit (int_of_num 2))],
                          ast.Lit (IntLit (int_of_num 31))]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                  [Pvar (implode (lit "v5"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                  [Pvar (implode (lit "v6"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                  [Pvar (implode (lit "v7"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                  [Pvar (implode (lit "v8"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                  [Pvar (implode (lit "v9"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
              Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_91 =
  write «source_lift_consts_is_trivial» source_lift_consts_is_trivial_v from_cakeProg_env_90 -/
def from_cakeProg_env_91 : sem_env v :=
  write (implode (lit "source_lift_consts_is_trivial")) source_lift_consts_is_trivial_v from_cakeProg_env_90

/- HOL4: source_lift_consts_make_name_v =
  Closure (merge_env from_cakeProg_env_91 (merge_env from_flatProg_env_54 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «constant_»)];
        App Implode
          [App Opapp
             [App Opapp [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»)); Var (Short «v1»)]; Lit (Char #"_")]]]) -/
def source_lift_consts_make_name_v : v :=
  Closure (merge_env from_cakeProg_env_91 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
            ast.Lit (StrLit (implode (lit "constant_")))],
        App Implode
          [App Opapp
              [App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_bvlProg"))
                        («namespace».Short (implode (lit "rich_list_replicate_4")))),
                    Ident («namespace».Short (implode (lit "v1")))],
                ast.Lit (ast.Char (CHR 95))]]])

/- HOL4: from_cakeProg_env_92 = write «source_lift_consts_make_name» source_lift_consts_make_name_v from_cakeProg_env_91 -/
def from_cakeProg_env_92 : sem_env v :=
  write (implode (lit "source_lift_consts_make_name")) source_lift_consts_make_name_v from_cakeProg_env_91

/- HOL4: source_lift_consts_emit_value_v =
  Closure (merge_env from_cakeProg_env_92 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon NONE [Pvar «v5»; Pvar «v4»],
            Mat (Var (Short «v4»))
              [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                Let (SOME «v1») (App Opapp [Var (Short «source_lift_consts_make_name»); Var (Short «v5»)])
                  (Con NONE
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                      Con NONE
                        [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)];
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Dlet»)))
                                 [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                                  Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v1»)]; Var (Short «v6»)];
                               Var (Short «v3»)];
                            App Opapp
                              [App Opapp [Var (Short «fupdate»); Var (Short «v2»)];
                               Con NONE [Var (Short «v1»); Con NONE []]]]]]))])])) -/
def source_lift_consts_emit_value_v : v :=
  Closure (merge_env from_cakeProg_env_92 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Let (some (implode (lit "v1")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_make_name"))),
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Con none
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Ident («namespace».Short (implode (lit "v1")))]],
                        Con none
                          [App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Dlet")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Nolocs")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pvar")))))
                                          [Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "fupdate"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con none [Ident («namespace».Short (implode (lit "v1"))), Con none []]]]]]))])]))

/- HOL4: from_cakeProg_env_93 =
  write «source_lift_consts_emit_value» source_lift_consts_emit_value_v from_cakeProg_env_92 -/
def from_cakeProg_env_93 : sem_env v :=
  write (implode (lit "source_lift_consts_emit_value")) source_lift_consts_emit_value_v from_cakeProg_env_92

/- HOL4: source_lift_consts_tree_exp_v =
  Closure (merge_env from_cakeProg_env_93 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Mat (Var (Short «v5»)) [(Pcon (SOME (Short «Lift»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def source_lift_consts_tree_exp_v : v :=
  Closure (merge_env from_cakeProg_env_93 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Lift"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_cakeProg_env_94 = write «source_lift_consts_tree_exp» source_lift_consts_tree_exp_v from_cakeProg_env_93 -/
def from_cakeProg_env_94 : sem_env v :=
  write (implode (lit "source_lift_consts_tree_exp")) source_lift_consts_tree_exp_v from_cakeProg_env_93

/- HOL4: source_lift_consts_is_word64_lit_v =
  Closure (merge_env from_cakeProg_env_94 (merge_env from_flatProg_env_54 init_env)) «v39»
    (Mat (Var (Short «v39»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v10»],
         Mat (Var (Short «v10»))
           [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v4»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v5»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v6»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v7»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v8»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v9»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v15»; Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v17»; Pvar «v16»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v25»; Pvar «v24»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v30»; Pvar «v29»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v32»; Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v34»; Pvar «v33»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v36»; Pvar «v35»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v38»; Pvar «v37»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_lift_consts_is_word64_lit_v : v :=
  Closure (merge_env from_cakeProg_env_94 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v39"))
    (Mat (Ident («namespace».Short (implode (lit "v39"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v10"))],
          Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                  [Pvar (implode (lit "v4"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                  [Pvar (implode (lit "v5"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                  [Pvar (implode (lit "v6"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                  [Pvar (implode (lit "v7"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                  [Pvar (implode (lit "v8"))],
                App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                  [Pvar (implode (lit "v9"))],
                App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_95 =
  write «source_lift_consts_is_word64_lit» source_lift_consts_is_word64_lit_v from_cakeProg_env_94 -/
def from_cakeProg_env_95 : sem_env v :=
  write (implode (lit "source_lift_consts_is_word64_lit")) source_lift_consts_is_word64_lit_v from_cakeProg_env_94

/- HOL4: source_lift_consts_is_shift_name_v =
  Recclosure (merge_env from_cakeProg_env_95 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_is_shift_name»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
          App Opapp
            [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)];
             Con (SOME (Short «::»))
               [Lit (StrLit «<<»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «>>»); Con (SOME (Short «::»)) [Lit (StrLit «~>>»); Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          App Opapp [Var (Short «source_lift_consts_is_shift_name»); Var (Short «v2»)])])]
    «source_lift_consts_is_shift_name» -/
def source_lift_consts_is_shift_name_v : v :=
  Recclosure (merge_env from_cakeProg_env_95 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_is_shift_name"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "<<"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit ">>"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "~>>"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "source_lift_consts_is_shift_name"))),
                  Ident («namespace».Short (implode (lit "v2")))])])]
    (implode (lit "source_lift_consts_is_shift_name"))

/- HOL4: from_cakeProg_env_96 =
  write «source_lift_consts_is_shift_name» source_lift_consts_is_shift_name_v from_cakeProg_env_95 -/
def from_cakeProg_env_96 : sem_env v :=
  write (implode (lit "source_lift_consts_is_shift_name")) source_lift_consts_is_shift_name_v from_cakeProg_env_95

/- HOL4: source_lift_consts_is_shift_call_v =
  Closure (merge_env from_cakeProg_env_96 (merge_env from_flatProg_env_54 init_env)) «v71»
    (Mat (Var (Short «v71»))
       [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v49»; Pvar «v48»],
         Log Andalso (App Equality [Var (Short «v49»); Con (SOME (Long «Ast» (Short «Opapp»))) []])
           (Mat (Var (Short «v48»))
              [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «::»)) [Pvar «v47»; Pvar «v46»],
                Mat (Var (Short «v47»))
                  [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v10»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v12»; Pvar «v11»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v13»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v15»; Pvar «v14»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v20»],
                    Mat (Var (Short «v46»))
                      [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                        Mat (Var (Short «v18»))
                          [(Pcon (SOME (Short «[]»)) [],
                            App Opapp [Var (Short «source_lift_consts_is_shift_name»); Var (Short «v20»)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]);
                   (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v22»; Pvar «v21»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v24»; Pvar «v23»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v32»; Pvar «v31»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v37»; Pvar «v36»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v39»; Pvar «v38»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v41»; Pvar «v40»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v43»; Pvar «v42»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v45»; Pvar «v44»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]));
        (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v55»; Pvar «v54»; Pvar «v53»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v57»; Pvar «v56»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v60»; Pvar «v59»; Pvar «v58»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v62»; Pvar «v61»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v64»; Pvar «v63»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v66»; Pvar «v65»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v68»; Pvar «v67»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v70»; Pvar «v69»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def source_lift_consts_is_shift_call_v : v :=
  Closure (merge_env from_cakeProg_env_96 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v71"))
    (Mat (Ident («namespace».Short (implode (lit "v71"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
          Log Andalso
            (App Equality
              [Ident («namespace».Short (implode (lit "v49"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) []])
            (Mat (Ident («namespace».Short (implode (lit "v48"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                  Mat (Ident («namespace».Short (implode (lit "v47"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                          [Pvar (implode (lit "v10"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                          [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Pvar (implode (lit "v13"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v46"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              App (Test (Compare Lt) IntT)
                                [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Mat (Ident («namespace».Short (implode (lit "v18"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_is_shift_name"))),
                                        Ident («namespace».Short (implode (lit "v20")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                    App (Test (Compare Lt) IntT)
                                      [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                          [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                          [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                          [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                          [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                          [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                          [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                          [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])])),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_97 =
  write «source_lift_consts_is_shift_call» source_lift_consts_is_shift_call_v from_cakeProg_env_96 -/
def from_cakeProg_env_97 : sem_env v :=
  write (implode (lit "source_lift_consts_is_shift_call")) source_lift_consts_is_shift_call_v from_cakeProg_env_96

/- HOL4: source_lift_consts_is_lit_shift_v =
  Closure (merge_env from_cakeProg_env_97 (merge_env from_flatProg_env_54 init_env)) «v8»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Log Andalso (App Opapp [Var (Short «source_lift_consts_is_word64_lit»); Var (Short «v4»)])
                      (Log Orelse
                         (App Opapp
                            [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v8»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Arith»)))
                                  [Con (SOME (Long «Ast» (Short «Shift»))) [Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                   Con (SOME (Long «Ast» (Short «Wordt»))) [Con (SOME (Long «Ast» (Short «W64»))) []]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Arith»)))
                                     [Con (SOME (Long «Ast» (Short «Shift»))) [Con (SOME (Long «Ast» (Short «Lsr»))) []];
                                      Con (SOME (Long «Ast» (Short «Wordt»))) [Con (SOME (Long «Ast» (Short «W64»))) []]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Arith»)))
                                        [Con (SOME (Long «Ast» (Short «Shift»)))
                                           [Con (SOME (Long «Ast» (Short «Asr»))) []];
                                         Con (SOME (Long «Ast» (Short «Wordt»)))
                                           [Con (SOME (Long «Ast» (Short «W64»))) []]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Arith»)))
                                           [Con (SOME (Long «Ast» (Short «Shift»)))
                                              [Con (SOME (Long «Ast» (Short «Ror»))) []];
                                            Con (SOME (Long «Ast» (Short «Wordt»)))
                                              [Con (SOME (Long «Ast» (Short «W64»))) []]]; Con (SOME (Short «[]»)) []]]]]])
                         (Log Andalso (App Equality [Var (Short «v8»); Con (SOME (Long «Ast» (Short «Opapp»))) []])
                            (App Opapp [Var (Short «source_lift_consts_is_shift_call»); Var (Short «v6»)]))));
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])])])) -/
def source_lift_consts_is_lit_shift_v : v :=
  Closure (merge_env from_cakeProg_env_97 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_word64_lit"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Log Orelse
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "member")))),
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Arith")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Shift")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lsl")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Wordt")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "W64")))))
                                              []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Arith")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Shift")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsr")))))
                                                  []],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Wordt")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "W64")))))
                                                  []]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Arith")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Shift")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Asr")))))
                                                      []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Wordt")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "W64")))))
                                                      []]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Arith")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Shift")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ror")))))
                                                          []],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Wordt")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "W64")))))
                                                          []]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                            (Log Andalso
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opapp")))))
                                    []])
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_shift_call"))),
                                  Ident («namespace».Short (implode (lit "v6")))])))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App (Test (Compare Lt) IntT)
                          [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])])]))

/- HOL4: from_cakeProg_env_98 =
  write «source_lift_consts_is_lit_shift» source_lift_consts_is_lit_shift_v from_cakeProg_env_97 -/
def from_cakeProg_env_98 : sem_env v :=
  write (implode (lit "source_lift_consts_is_lit_shift")) source_lift_consts_is_lit_shift_v from_cakeProg_env_97

/- HOL4: source_lift_consts_allow_lift_v =
  Closure (merge_env from_cakeProg_env_98 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (Log Andalso
          (App (Arith Not BoolT) [App Equality [Var (Short «v2»); Con (SOME (Long «Ast» (Short «Equality»))) []]])
          (App (Arith Not BoolT)
             [App Opapp [App Opapp [Var (Short «source_lift_consts_is_lit_shift»); Var (Short «v2»)]; Var (Short «v1»)]]))) -/
def source_lift_consts_allow_lift_v : v :=
  Closure (merge_env from_cakeProg_env_98 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Log Andalso
        (App (Arith ast.Not BoolT)
          [App Equality
              [Ident («namespace».Short (implode (lit "v2"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) []]])
        (App (Arith ast.Not BoolT)
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "source_lift_consts_is_lit_shift"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]])))

/- HOL4: from_cakeProg_env_99 =
  write «source_lift_consts_allow_lift» source_lift_consts_allow_lift_v from_cakeProg_env_98 -/
def from_cakeProg_env_99 : sem_env v :=
  write (implode (lit "source_lift_consts_allow_lift")) source_lift_consts_allow_lift_v from_cakeProg_env_98

/- HOL4: source_lift_consts_tree_fvs_v =
  Closure (merge_env from_cakeProg_env_99 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Mat (Var (Short «v5»)) [(Pcon (SOME (Short «Lift»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def source_lift_consts_tree_fvs_v : v :=
  Closure (merge_env from_cakeProg_env_99 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Lift"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_cakeProg_env_100 = write «source_lift_consts_tree_fvs» source_lift_consts_tree_fvs_v from_cakeProg_env_99 -/
def from_cakeProg_env_100 : sem_env v :=
  write (implode (lit "source_lift_consts_tree_fvs")) source_lift_consts_tree_fvs_v from_cakeProg_env_99

/- HOL4: source_lift_consts_choose_name_v =
  Closure (merge_env from_cakeProg_env_100 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v8»
       (Fun «v7»
          (Mat (Var (Short «v7»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Mat (Var (Short «v4»))
                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                   If
                     (Log Andalso
                        (App Equality
                           [App Opapp
                              [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v8»)];
                            Con (SOME (Short «None»)) []])
                        (App Equality
                           [App Opapp
                              [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v8»)];
                            Con (SOME (Short «None»)) []]))
                     (Con NONE
                        [Var (Short «v8»);
                         Con NONE
                           [Var (Short «v5»);
                            Con NONE
                              [Var (Short «v3»);
                               App Opapp
                                 [App Opapp [Var (Short «fupdate»); Var (Short «v2»)];
                                  Con NONE [Var (Short «v8»); Con NONE []]]]]])
                     (Let (SOME «v1») (App Opapp [Var (Short «source_lift_consts_make_name»); Var (Short «v5»)])
                        (Con NONE
                           [Var (Short «v1»);
                            Con NONE
                              [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)];
                               Con NONE
                                 [Var (Short «v3»);
                                  App Opapp
                                    [App Opapp
                                       [Var (Short «fupdate»);
                                        App Opapp
                                          [App Opapp [Var (Short «fupdate»); Var (Short «v2»)];
                                           Con NONE [Var (Short «v8»); Con NONE []]]];
                                     Con NONE [Var (Short «v1»); Con NONE []]]]]])))])]))) -/
def source_lift_consts_choose_name_v : v :=
  Closure (merge_env from_cakeProg_env_100 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v7"))
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    ast.If
                      (Log Andalso
                        (App Equality
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Map"))
                                        («namespace».Short (implode (lit "lookup")))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Con (some («namespace».Short (implode (lit "None")))) []])
                        (App Equality
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Map"))
                                        («namespace».Short (implode (lit "lookup")))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Con (some («namespace».Short (implode (lit "None")))) []]))
                      (Con none
                        [Ident («namespace».Short (implode (lit "v8"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "fupdate"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Con none [Ident («namespace».Short (implode (lit "v8"))), Con none []]]]]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_make_name"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (Con none
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con none
                              [App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v5"))), ast.Lit (IntLit (int_of_num 1))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "fupdate"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v8"))), Con none []]]],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v1"))), Con none []]]]]])))])])))

/- HOL4: from_cakeProg_env_101 =
  write «source_lift_consts_choose_name» source_lift_consts_choose_name_v from_cakeProg_env_100 -/
def from_cakeProg_env_101 : sem_env v :=
  write (implode (lit "source_lift_consts_choose_name")) source_lift_consts_choose_name_v from_cakeProg_env_100

/- HOL4: source_lift_consts_emit_dec_v =
  Closure (merge_env from_cakeProg_env_101 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [Var (Short «v4»);
                   Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)]])])])) -/
def source_lift_consts_emit_dec_v : v :=
  Closure (merge_env from_cakeProg_env_101 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con none
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: from_cakeProg_env_102 = write «source_lift_consts_emit_dec» source_lift_consts_emit_dec_v from_cakeProg_env_101 -/
def from_cakeProg_env_102 : sem_env v :=
  write (implode (lit "source_lift_consts_emit_dec")) source_lift_consts_emit_dec_v from_cakeProg_env_101

/- HOL4: source_lift_consts_choose_names_v =
  Recclosure (merge_env from_cakeProg_env_102 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_choose_names»,«v11»,
      Fun «v9»
        (Fun «v10»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v10»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                Let (SOME «v6»)
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «source_lift_consts_choose_name»); Var (Short «v11»)]; Var (Short «v8»)];
                      Var (Short «v10»)])
                  (Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                       Let (SOME «v3»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_lift_consts_choose_names»); Var (Short «v11»)];
                                Var (Short «v7»)]; Var (Short «v4»)])
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])]))]))])))]
    «source_lift_consts_choose_names» -/
def source_lift_consts_choose_names_v : v :=
  Recclosure (merge_env from_cakeProg_env_102 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_choose_names"), implode (lit "v11"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v10")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Let (some (implode (lit "v6")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_choose_name"))),
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (Mat (Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          Let (some (implode (lit "v3")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_choose_names"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v4")))])
                            (Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v1")))])]))]))])))]
    (implode (lit "source_lift_consts_choose_names"))

/- HOL4: from_cakeProg_env_103 =
  write «source_lift_consts_choose_names» source_lift_consts_choose_names_v from_cakeProg_env_102 -/
def from_cakeProg_env_103 : sem_env v :=
  write (implode (lit "source_lift_consts_choose_names")) source_lift_consts_choose_names_v from_cakeProg_env_102

end from_cakeProg
