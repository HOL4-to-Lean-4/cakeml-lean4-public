import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg2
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
/- HOL4: <pretty text omitted: 104945 term nodes> -/
def source_lift_consts_lift_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_103 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_lift_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                          Pvar (implode (lit "v4"))],
                      ast.If
                        (Log Andalso
                          (Log Andalso
                            (Log Andalso (Ident («namespace».Short (implode (lit "v5"))))
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Con (some («namespace».Short (implode (lit "Liftvalues")))) []])
                                (Log Andalso
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "Liftfunctions")))) []])
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                      Ident («namespace».Short (implode (lit "v7")))]))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v12")))]))
                          (App (Arith ast.Not BoolT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_trivial"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                              Con (some («namespace».Short (implode (lit "Liftfunctions")))) []],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Lift"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_emit_value"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Lift"))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v4")))]]))]))))),
      (implode (lit "source_lift_consts_lower_exp"), implode (lit "v163"),
        Fun (implode (lit "v164"))
          (Fun (implode (lit "v165"))
            (Fun (implode (lit "v166"))
              (Fun (implode (lit "v167"))
                (Mat (Ident («namespace».Short (implode (lit "v167"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160")),
                          Pvar (implode (lit "v159"))],
                      Mat (Ident («namespace».Short (implode (lit "v162"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Ident («namespace».Short (implode (lit "v163")))],
                                                          Ident («namespace».Short (implode (lit "v164")))],
                                                      Ident («namespace».Short (implode (lit "v165")))],
                                                  Ident («namespace».Short (implode (lit "v166")))],
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Raise")))))
                                              [Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Handle")))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                  Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                Ident («namespace».Short (implode (lit "v15")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v19"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Ident («namespace».Short (implode (lit "v19")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Let (some (implode (lit "v22")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_lift_exps"))),
                                                  Ident («namespace».Short (implode (lit "v163")))],
                                              Ident («namespace».Short (implode (lit "v164")))],
                                          Ident («namespace».Short (implode (lit "v165")))],
                                      Ident («namespace».Short (implode (lit "v166")))],
                                  Ident («namespace».Short (implode (lit "v159")))])
                              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v20")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v25"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_rename_var"))),
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v25")))]],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v30")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                                  Ident («namespace».Short (implode (lit "v164")))],
                                              Con none [Ident («namespace».Short (implode (lit "v36"))), Con none []]])
                                          (Let (some (implode (lit "v29")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v36")))])
                                            (Let (some (implode (lit "v28")))
                                              (ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_tree_exp"))),
                                                        Ident («namespace».Short (implode (lit "v34")))]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lower_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))]))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Fun")))))
                                                          [Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v27")))],
                                                        Ident («namespace».Short (implode (lit "v26")))])])))),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Fun")))))
                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                            Let (some (implode (lit "v40")))
                              (ast.If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_allow_lift"))),
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Ident («namespace».Short (implode (lit "v163"))))
                                (Con (some («namespace».Short (implode (lit "Keepvalue")))) []))
                              (Let (some (implode (lit "v39")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v164")))],
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v159")))])
                                (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                  [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v37")))])]))),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Log")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Log")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                        Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_lift_exp"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v163")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v164")))],
                                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                                Ident («namespace».Short (implode (lit "v46")))],
                                                            Ident («namespace».Short (implode (lit "v52")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Log")))))
                                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                                      Ident («namespace».Short (implode (lit "v47"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v43")))])]))])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Log")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56"))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v166")))])])])]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v77"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v77"))),
                                                      Ident («namespace».Short (implode (lit "v76"))),
                                                      Ident («namespace».Short (implode (lit "v75")))],
                                                  Ident («namespace».Short (implode (lit "v166")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Let (some (implode (lit "v66")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v74")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                            Let (some (implode (lit "v63")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v64")))],
                                                                  Ident («namespace».Short (implode (lit "v72")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v62")),
                                                                        Pvar (implode (lit "v61"))],
                                                                    Let (some (implode (lit "v60")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_lift_consts_lift_exp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v164")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v165")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v61")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v70")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v60"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v59")),
                                                                                Pvar (implode (lit "v58"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "If")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v65"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v62"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58")))])]))]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Ident («namespace».Short (implode (lit "v77"))),
                                                            Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Ident («namespace».Short (implode (lit "v87"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                  Let (some (implode (lit "v83")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v85")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Let (some (implode (lit "v80")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v81")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v86")))]],
                                                Ident («namespace».Short (implode (lit "v84")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                              [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Ident («namespace».Short (implode (lit "v79")))],
                                                      Ident («namespace».Short (implode (lit "v78")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Let")))))
                                        [Ident («namespace».Short (implode (lit "v119"))),
                                          Ident («namespace».Short (implode (lit "v118"))),
                                          Ident («namespace».Short (implode (lit "v117")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                Ident («namespace».Short (implode (lit "v118"))),
                                                Ident («namespace».Short (implode (lit "v117")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Let (some (implode (lit "v93")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Let (some (implode (lit "v90")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                                  Ident («namespace».Short (implode (lit "v114")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v89")),
                                                                        Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Let")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v89")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v88")))])]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v109"))],
                                                    Let (some (implode (lit "v108")))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_tree_exp"))),
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Let (some (implode (lit "v107")))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_tree_fvs"))),
                                                            Ident («namespace».Short (implode (lit "v116")))])
                                                        (ast.If
                                                          (Log Andalso
                                                            (Log Andalso
                                                              (App (Arith ast.Not BoolT)
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "v163"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Keepvalue"))))
                                                                        []]])
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_is_fun"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))]))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "from_cakeprog_mlmap_disjoint"))),
                                                                    Ident («namespace».Short (implode (lit "v107")))],
                                                                Ident («namespace».Short (implode (lit "v164")))]))
                                                          (Let (some (implode (lit "v100")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lower_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v99")),
                                                                      Pvar (implode (lit "v98"))],
                                                                  Let (some (implode (lit "v97")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_choose_name"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v164")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v98")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v97"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v96")),
                                                                              Pvar (implode (lit "v95"))],
                                                                          Let (some (implode (lit "v94")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_lift_consts_emit_dec"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Dlet")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Nolocs")))))
                                                                                          [],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pvar")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v99")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95")))])
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_lift_consts_lift_exp"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v163")))],
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Map"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "delete")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v164")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109")))]],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "fupdate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v165")))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v96")))]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v94")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v114")))]))]))]))
                                                          (Let (some (implode (lit "v106")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v105")),
                                                                      Pvar (implode (lit "v104"))],
                                                                  Let (some (implode (lit "v103")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_lift_consts_lift_exp"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v163")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "fupdate"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v164")))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            Con none []]]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Map"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "delete")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v165")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v104")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v114")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v103"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v102")),
                                                                              Pvar (implode (lit "v101"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Let")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v109")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v105"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v101")))])]))])))))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v110"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Letrec")))))
                                        [Ident («namespace».Short (implode (lit "v146"))),
                                          Ident («namespace».Short (implode (lit "v145")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                  Let (some (implode (lit "v142")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v146")))])
                                    (ast.If
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "v163"))),
                                                Con (some («namespace».Short (implode (lit "Keepvalue")))) []]])
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                                Ident («namespace».Short (implode (lit "v161")))],
                                            Ident («namespace».Short (implode (lit "v164")))]))
                                      (Let (some (implode (lit "v128")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_choose_names"))),
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v166")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v128"))))
                                          [(Pcon none [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                                              Let (some (implode (lit "v125")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                                                        Ident («namespace».Short (implode (lit "v165")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v142"))),
                                                            Ident («namespace».Short (implode (lit "v127")))]]])
                                                (Let (some (implode (lit "v124")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_delete_all"))),
                                                          Ident («namespace».Short (implode (lit "v142")))],
                                                      Ident («namespace».Short (implode (lit "v164")))])
                                                  (Let (some (implode (lit "v123")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_funs"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_bind_all"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v142")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))]],
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "zip")))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "o"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v146")))]]]],
                                                        Ident («namespace».Short (implode (lit "v143")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                                          Let (some (implode (lit "v120")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_emit_dec"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Dletrec")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Nolocs")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))]],
                                                                Ident («namespace».Short (implode (lit "v121")))])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v125")))],
                                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v144")))]))]))))]))
                                      (Let (some (implode (lit "v141")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v164")))])
                                        (Let (some (implode (lit "v140")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v165")))])
                                          (Let (some (implode (lit "v134")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_lift_funs"))),
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v140")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Fun (implode (lit "v139"))
                                                              (Mat (Ident («namespace».Short (implode (lit "v139"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v138")),
                                                                        Pvar (implode (lit "v137"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v137"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v136")),
                                                                              Pvar (implode (lit "v135"))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v138"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v136")))])])])],
                                                        Ident («namespace».Short (implode (lit "v146")))]],
                                                Ident («namespace».Short (implode (lit "v143")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                              [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                  Let (some (implode (lit "v131")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_exp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v163")))],
                                                                    Ident («namespace».Short (implode (lit "v141")))],
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Ident («namespace».Short (implode (lit "v144")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v131"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Letrec")))))
                                                                [Ident («namespace».Short (implode (lit "v133"))),
                                                                  Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v129")))])]))]))))))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Tannot")))))
                                  [Ident («namespace».Short (implode (lit "v148"))),
                                    Ident («namespace».Short (implode (lit "v147")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lannot")))))
                                  [Ident («namespace».Short (implode (lit "v150"))),
                                    Ident («namespace».Short (implode (lit "v149")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                                  [Ident («namespace».Short (implode (lit "v152"))),
                                    Ident («namespace».Short (implode (lit "v151")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v158"))),
                                          Ident («namespace».Short (implode (lit "v157")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                                  Mat (Ident («namespace».Short (implode (lit "v155"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_lift_exp"))),
                                                            Ident («namespace».Short (implode (lit "v163")))],
                                                        Ident («namespace».Short (implode (lit "v164")))],
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v166")))],
                                            Ident («namespace».Short (implode (lit "v156")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Assert")))))
                                              [Ident («namespace».Short (implode (lit "v158"))),
                                                Ident («namespace».Short (implode (lit "v157")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])])])]))))),
      (implode (lit "source_lift_consts_lift_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lift_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))])]))]))]))))),
      (implode (lit "source_lift_consts_lift_pes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v16"))
                (Fun (implode (lit "v17"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v15")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lift_exp"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_bind_all"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_delete_all"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v14")))]],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_lift_pes"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])]))])))])])))))),
      (implode (lit "source_lift_consts_lift_funs"), implode (lit "v15"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v19"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v17")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Let (some (implode (lit "v8")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con none [Ident («namespace».Short (implode (lit "v9"))), Con none []]])
                                    (Let (some (implode (lit "v7")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Map"))
                                                  («namespace».Short (implode (lit "delete")))),
                                              Ident («namespace».Short (implode (lit "v16")))],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Let (some (implode (lit "v6")))
                                        (ast.If
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_tree_exp"))),
                                                  Ident («namespace».Short (implode (lit "v12")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lower_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))]))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v1")))])]))]))))])])])))))]
    (implode (lit "source_lift_consts_lift_exp"))

/- HOL4: <pretty text omitted: 104965 term nodes> -/
def source_lift_consts_lift_exps_v : v :=
  Recclosure (merge_env from_cakeProg_env_103 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_lift_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                          Pvar (implode (lit "v4"))],
                      ast.If
                        (Log Andalso
                          (Log Andalso
                            (Log Andalso (Ident («namespace».Short (implode (lit "v5"))))
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Con (some («namespace».Short (implode (lit "Liftvalues")))) []])
                                (Log Andalso
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "Liftfunctions")))) []])
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                      Ident («namespace».Short (implode (lit "v7")))]))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v12")))]))
                          (App (Arith ast.Not BoolT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_trivial"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                              Con (some («namespace».Short (implode (lit "Liftfunctions")))) []],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Lift"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_emit_value"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Lift"))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v4")))]]))]))))),
      (implode (lit "source_lift_consts_lower_exp"), implode (lit "v163"),
        Fun (implode (lit "v164"))
          (Fun (implode (lit "v165"))
            (Fun (implode (lit "v166"))
              (Fun (implode (lit "v167"))
                (Mat (Ident («namespace».Short (implode (lit "v167"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160")),
                          Pvar (implode (lit "v159"))],
                      Mat (Ident («namespace».Short (implode (lit "v162"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Ident («namespace».Short (implode (lit "v163")))],
                                                          Ident («namespace».Short (implode (lit "v164")))],
                                                      Ident («namespace».Short (implode (lit "v165")))],
                                                  Ident («namespace».Short (implode (lit "v166")))],
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Raise")))))
                                              [Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Handle")))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                  Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                Ident («namespace».Short (implode (lit "v15")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v19"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Ident («namespace».Short (implode (lit "v19")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Let (some (implode (lit "v22")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_lift_exps"))),
                                                  Ident («namespace».Short (implode (lit "v163")))],
                                              Ident («namespace».Short (implode (lit "v164")))],
                                          Ident («namespace».Short (implode (lit "v165")))],
                                      Ident («namespace».Short (implode (lit "v166")))],
                                  Ident («namespace».Short (implode (lit "v159")))])
                              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v20")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v25"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_rename_var"))),
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v25")))]],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v30")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                                  Ident («namespace».Short (implode (lit "v164")))],
                                              Con none [Ident («namespace».Short (implode (lit "v36"))), Con none []]])
                                          (Let (some (implode (lit "v29")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v36")))])
                                            (Let (some (implode (lit "v28")))
                                              (ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_tree_exp"))),
                                                        Ident («namespace».Short (implode (lit "v34")))]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lower_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))]))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Fun")))))
                                                          [Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v27")))],
                                                        Ident («namespace».Short (implode (lit "v26")))])])))),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Fun")))))
                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                            Let (some (implode (lit "v40")))
                              (ast.If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_allow_lift"))),
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Ident («namespace».Short (implode (lit "v163"))))
                                (Con (some («namespace».Short (implode (lit "Keepvalue")))) []))
                              (Let (some (implode (lit "v39")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v164")))],
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v159")))])
                                (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                  [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v37")))])]))),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Log")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Log")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                        Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_lift_exp"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v163")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v164")))],
                                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                                Ident («namespace».Short (implode (lit "v46")))],
                                                            Ident («namespace».Short (implode (lit "v52")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Log")))))
                                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                                      Ident («namespace».Short (implode (lit "v47"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v43")))])]))])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Log")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56"))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v166")))])])])]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v77"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v77"))),
                                                      Ident («namespace».Short (implode (lit "v76"))),
                                                      Ident («namespace».Short (implode (lit "v75")))],
                                                  Ident («namespace».Short (implode (lit "v166")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Let (some (implode (lit "v66")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v74")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                            Let (some (implode (lit "v63")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v64")))],
                                                                  Ident («namespace».Short (implode (lit "v72")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v62")),
                                                                        Pvar (implode (lit "v61"))],
                                                                    Let (some (implode (lit "v60")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_lift_consts_lift_exp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v164")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v165")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v61")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v70")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v60"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v59")),
                                                                                Pvar (implode (lit "v58"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "If")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v65"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v62"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58")))])]))]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Ident («namespace».Short (implode (lit "v77"))),
                                                            Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Ident («namespace».Short (implode (lit "v87"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                  Let (some (implode (lit "v83")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v85")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Let (some (implode (lit "v80")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v81")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v86")))]],
                                                Ident («namespace».Short (implode (lit "v84")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                              [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Ident («namespace».Short (implode (lit "v79")))],
                                                      Ident («namespace».Short (implode (lit "v78")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Let")))))
                                        [Ident («namespace».Short (implode (lit "v119"))),
                                          Ident («namespace».Short (implode (lit "v118"))),
                                          Ident («namespace».Short (implode (lit "v117")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                Ident («namespace».Short (implode (lit "v118"))),
                                                Ident («namespace».Short (implode (lit "v117")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Let (some (implode (lit "v93")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Let (some (implode (lit "v90")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                                  Ident («namespace».Short (implode (lit "v114")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v89")),
                                                                        Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Let")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v89")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v88")))])]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v109"))],
                                                    Let (some (implode (lit "v108")))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_tree_exp"))),
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Let (some (implode (lit "v107")))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_tree_fvs"))),
                                                            Ident («namespace».Short (implode (lit "v116")))])
                                                        (ast.If
                                                          (Log Andalso
                                                            (Log Andalso
                                                              (App (Arith ast.Not BoolT)
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "v163"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Keepvalue"))))
                                                                        []]])
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_is_fun"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))]))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "from_cakeprog_mlmap_disjoint"))),
                                                                    Ident («namespace».Short (implode (lit "v107")))],
                                                                Ident («namespace».Short (implode (lit "v164")))]))
                                                          (Let (some (implode (lit "v100")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lower_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v99")),
                                                                      Pvar (implode (lit "v98"))],
                                                                  Let (some (implode (lit "v97")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_choose_name"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v164")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v98")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v97"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v96")),
                                                                              Pvar (implode (lit "v95"))],
                                                                          Let (some (implode (lit "v94")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_lift_consts_emit_dec"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Dlet")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Nolocs")))))
                                                                                          [],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pvar")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v99")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95")))])
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_lift_consts_lift_exp"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v163")))],
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Map"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "delete")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v164")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109")))]],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "fupdate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v165")))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v96")))]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v94")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v114")))]))]))]))
                                                          (Let (some (implode (lit "v106")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v105")),
                                                                      Pvar (implode (lit "v104"))],
                                                                  Let (some (implode (lit "v103")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_lift_consts_lift_exp"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v163")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "fupdate"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v164")))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            Con none []]]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Map"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "delete")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v165")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v104")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v114")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v103"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v102")),
                                                                              Pvar (implode (lit "v101"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Let")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v109")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v105"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v101")))])]))])))))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v110"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Letrec")))))
                                        [Ident («namespace».Short (implode (lit "v146"))),
                                          Ident («namespace».Short (implode (lit "v145")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                  Let (some (implode (lit "v142")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v146")))])
                                    (ast.If
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "v163"))),
                                                Con (some («namespace».Short (implode (lit "Keepvalue")))) []]])
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                                Ident («namespace».Short (implode (lit "v161")))],
                                            Ident («namespace».Short (implode (lit "v164")))]))
                                      (Let (some (implode (lit "v128")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_choose_names"))),
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v166")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v128"))))
                                          [(Pcon none [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                                              Let (some (implode (lit "v125")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                                                        Ident («namespace».Short (implode (lit "v165")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v142"))),
                                                            Ident («namespace».Short (implode (lit "v127")))]]])
                                                (Let (some (implode (lit "v124")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_delete_all"))),
                                                          Ident («namespace».Short (implode (lit "v142")))],
                                                      Ident («namespace».Short (implode (lit "v164")))])
                                                  (Let (some (implode (lit "v123")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_funs"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_bind_all"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v142")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))]],
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "zip")))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "o"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v146")))]]]],
                                                        Ident («namespace».Short (implode (lit "v143")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                                          Let (some (implode (lit "v120")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_emit_dec"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Dletrec")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Nolocs")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))]],
                                                                Ident («namespace».Short (implode (lit "v121")))])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v125")))],
                                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v144")))]))]))))]))
                                      (Let (some (implode (lit "v141")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v164")))])
                                        (Let (some (implode (lit "v140")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v165")))])
                                          (Let (some (implode (lit "v134")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_lift_funs"))),
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v140")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Fun (implode (lit "v139"))
                                                              (Mat (Ident («namespace».Short (implode (lit "v139"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v138")),
                                                                        Pvar (implode (lit "v137"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v137"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v136")),
                                                                              Pvar (implode (lit "v135"))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v138"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v136")))])])])],
                                                        Ident («namespace».Short (implode (lit "v146")))]],
                                                Ident («namespace».Short (implode (lit "v143")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                              [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                  Let (some (implode (lit "v131")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_exp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v163")))],
                                                                    Ident («namespace».Short (implode (lit "v141")))],
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Ident («namespace».Short (implode (lit "v144")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v131"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Letrec")))))
                                                                [Ident («namespace».Short (implode (lit "v133"))),
                                                                  Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v129")))])]))]))))))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Tannot")))))
                                  [Ident («namespace».Short (implode (lit "v148"))),
                                    Ident («namespace».Short (implode (lit "v147")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lannot")))))
                                  [Ident («namespace».Short (implode (lit "v150"))),
                                    Ident («namespace».Short (implode (lit "v149")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                                  [Ident («namespace».Short (implode (lit "v152"))),
                                    Ident («namespace».Short (implode (lit "v151")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v158"))),
                                          Ident («namespace».Short (implode (lit "v157")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                                  Mat (Ident («namespace».Short (implode (lit "v155"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_lift_exp"))),
                                                            Ident («namespace».Short (implode (lit "v163")))],
                                                        Ident («namespace».Short (implode (lit "v164")))],
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v166")))],
                                            Ident («namespace».Short (implode (lit "v156")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Assert")))))
                                              [Ident («namespace».Short (implode (lit "v158"))),
                                                Ident («namespace».Short (implode (lit "v157")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])])])]))))),
      (implode (lit "source_lift_consts_lift_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lift_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))])]))]))]))))),
      (implode (lit "source_lift_consts_lift_pes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v16"))
                (Fun (implode (lit "v17"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v15")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lift_exp"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_bind_all"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_delete_all"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v14")))]],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_lift_pes"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])]))])))])])))))),
      (implode (lit "source_lift_consts_lift_funs"), implode (lit "v15"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v19"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v17")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Let (some (implode (lit "v8")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con none [Ident («namespace».Short (implode (lit "v9"))), Con none []]])
                                    (Let (some (implode (lit "v7")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Map"))
                                                  («namespace».Short (implode (lit "delete")))),
                                              Ident («namespace».Short (implode (lit "v16")))],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Let (some (implode (lit "v6")))
                                        (ast.If
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_tree_exp"))),
                                                  Ident («namespace».Short (implode (lit "v12")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lower_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))]))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v1")))])]))]))))])])])))))]
    (implode (lit "source_lift_consts_lift_exps"))

/- HOL4: <pretty text omitted: 104965 term nodes> -/
def source_lift_consts_lift_funs_v : v :=
  Recclosure (merge_env from_cakeProg_env_103 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_lift_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                          Pvar (implode (lit "v4"))],
                      ast.If
                        (Log Andalso
                          (Log Andalso
                            (Log Andalso (Ident («namespace».Short (implode (lit "v5"))))
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Con (some («namespace».Short (implode (lit "Liftvalues")))) []])
                                (Log Andalso
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "Liftfunctions")))) []])
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                      Ident («namespace».Short (implode (lit "v7")))]))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v12")))]))
                          (App (Arith ast.Not BoolT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_trivial"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                              Con (some («namespace».Short (implode (lit "Liftfunctions")))) []],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Lift"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_emit_value"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Lift"))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v4")))]]))]))))),
      (implode (lit "source_lift_consts_lower_exp"), implode (lit "v163"),
        Fun (implode (lit "v164"))
          (Fun (implode (lit "v165"))
            (Fun (implode (lit "v166"))
              (Fun (implode (lit "v167"))
                (Mat (Ident («namespace».Short (implode (lit "v167"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160")),
                          Pvar (implode (lit "v159"))],
                      Mat (Ident («namespace».Short (implode (lit "v162"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Ident («namespace».Short (implode (lit "v163")))],
                                                          Ident («namespace».Short (implode (lit "v164")))],
                                                      Ident («namespace».Short (implode (lit "v165")))],
                                                  Ident («namespace».Short (implode (lit "v166")))],
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Raise")))))
                                              [Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Handle")))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                  Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                Ident («namespace».Short (implode (lit "v15")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v19"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Ident («namespace».Short (implode (lit "v19")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Let (some (implode (lit "v22")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_lift_exps"))),
                                                  Ident («namespace».Short (implode (lit "v163")))],
                                              Ident («namespace».Short (implode (lit "v164")))],
                                          Ident («namespace».Short (implode (lit "v165")))],
                                      Ident («namespace».Short (implode (lit "v166")))],
                                  Ident («namespace».Short (implode (lit "v159")))])
                              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v20")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v25"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_rename_var"))),
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v25")))]],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v30")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                                  Ident («namespace».Short (implode (lit "v164")))],
                                              Con none [Ident («namespace».Short (implode (lit "v36"))), Con none []]])
                                          (Let (some (implode (lit "v29")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v36")))])
                                            (Let (some (implode (lit "v28")))
                                              (ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_tree_exp"))),
                                                        Ident («namespace».Short (implode (lit "v34")))]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lower_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))]))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Fun")))))
                                                          [Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v27")))],
                                                        Ident («namespace».Short (implode (lit "v26")))])])))),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Fun")))))
                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                            Let (some (implode (lit "v40")))
                              (ast.If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_allow_lift"))),
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Ident («namespace».Short (implode (lit "v163"))))
                                (Con (some («namespace».Short (implode (lit "Keepvalue")))) []))
                              (Let (some (implode (lit "v39")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v164")))],
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v159")))])
                                (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                  [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v37")))])]))),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Log")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Log")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                        Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_lift_exp"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v163")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v164")))],
                                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                                Ident («namespace».Short (implode (lit "v46")))],
                                                            Ident («namespace».Short (implode (lit "v52")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Log")))))
                                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                                      Ident («namespace».Short (implode (lit "v47"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v43")))])]))])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Log")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56"))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v166")))])])])]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v77"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v77"))),
                                                      Ident («namespace».Short (implode (lit "v76"))),
                                                      Ident («namespace».Short (implode (lit "v75")))],
                                                  Ident («namespace».Short (implode (lit "v166")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Let (some (implode (lit "v66")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v74")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                            Let (some (implode (lit "v63")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v64")))],
                                                                  Ident («namespace».Short (implode (lit "v72")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v62")),
                                                                        Pvar (implode (lit "v61"))],
                                                                    Let (some (implode (lit "v60")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_lift_consts_lift_exp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v164")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v165")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v61")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v70")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v60"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v59")),
                                                                                Pvar (implode (lit "v58"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "If")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v65"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v62"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58")))])]))]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Ident («namespace».Short (implode (lit "v77"))),
                                                            Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Ident («namespace».Short (implode (lit "v87"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                  Let (some (implode (lit "v83")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v85")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Let (some (implode (lit "v80")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v81")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v86")))]],
                                                Ident («namespace».Short (implode (lit "v84")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                              [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Ident («namespace».Short (implode (lit "v79")))],
                                                      Ident («namespace».Short (implode (lit "v78")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Let")))))
                                        [Ident («namespace».Short (implode (lit "v119"))),
                                          Ident («namespace».Short (implode (lit "v118"))),
                                          Ident («namespace».Short (implode (lit "v117")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                Ident («namespace».Short (implode (lit "v118"))),
                                                Ident («namespace».Short (implode (lit "v117")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Let (some (implode (lit "v93")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Let (some (implode (lit "v90")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                                  Ident («namespace».Short (implode (lit "v114")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v89")),
                                                                        Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Let")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v89")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v88")))])]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v109"))],
                                                    Let (some (implode (lit "v108")))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_tree_exp"))),
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Let (some (implode (lit "v107")))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_tree_fvs"))),
                                                            Ident («namespace».Short (implode (lit "v116")))])
                                                        (ast.If
                                                          (Log Andalso
                                                            (Log Andalso
                                                              (App (Arith ast.Not BoolT)
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "v163"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Keepvalue"))))
                                                                        []]])
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_is_fun"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))]))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "from_cakeprog_mlmap_disjoint"))),
                                                                    Ident («namespace».Short (implode (lit "v107")))],
                                                                Ident («namespace».Short (implode (lit "v164")))]))
                                                          (Let (some (implode (lit "v100")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lower_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v99")),
                                                                      Pvar (implode (lit "v98"))],
                                                                  Let (some (implode (lit "v97")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_choose_name"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v164")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v98")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v97"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v96")),
                                                                              Pvar (implode (lit "v95"))],
                                                                          Let (some (implode (lit "v94")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_lift_consts_emit_dec"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Dlet")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Nolocs")))))
                                                                                          [],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pvar")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v99")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95")))])
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_lift_consts_lift_exp"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v163")))],
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Map"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "delete")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v164")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109")))]],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "fupdate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v165")))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v96")))]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v94")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v114")))]))]))]))
                                                          (Let (some (implode (lit "v106")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v105")),
                                                                      Pvar (implode (lit "v104"))],
                                                                  Let (some (implode (lit "v103")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_lift_consts_lift_exp"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v163")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "fupdate"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v164")))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            Con none []]]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Map"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "delete")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v165")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v104")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v114")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v103"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v102")),
                                                                              Pvar (implode (lit "v101"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Let")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v109")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v105"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v101")))])]))])))))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v110"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Letrec")))))
                                        [Ident («namespace».Short (implode (lit "v146"))),
                                          Ident («namespace».Short (implode (lit "v145")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                  Let (some (implode (lit "v142")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v146")))])
                                    (ast.If
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "v163"))),
                                                Con (some («namespace».Short (implode (lit "Keepvalue")))) []]])
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                                Ident («namespace».Short (implode (lit "v161")))],
                                            Ident («namespace».Short (implode (lit "v164")))]))
                                      (Let (some (implode (lit "v128")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_choose_names"))),
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v166")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v128"))))
                                          [(Pcon none [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                                              Let (some (implode (lit "v125")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                                                        Ident («namespace».Short (implode (lit "v165")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v142"))),
                                                            Ident («namespace».Short (implode (lit "v127")))]]])
                                                (Let (some (implode (lit "v124")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_delete_all"))),
                                                          Ident («namespace».Short (implode (lit "v142")))],
                                                      Ident («namespace».Short (implode (lit "v164")))])
                                                  (Let (some (implode (lit "v123")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_funs"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_bind_all"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v142")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))]],
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "zip")))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "o"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v146")))]]]],
                                                        Ident («namespace».Short (implode (lit "v143")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                                          Let (some (implode (lit "v120")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_emit_dec"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Dletrec")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Nolocs")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))]],
                                                                Ident («namespace».Short (implode (lit "v121")))])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v125")))],
                                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v144")))]))]))))]))
                                      (Let (some (implode (lit "v141")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v164")))])
                                        (Let (some (implode (lit "v140")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v165")))])
                                          (Let (some (implode (lit "v134")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_lift_funs"))),
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v140")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Fun (implode (lit "v139"))
                                                              (Mat (Ident («namespace».Short (implode (lit "v139"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v138")),
                                                                        Pvar (implode (lit "v137"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v137"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v136")),
                                                                              Pvar (implode (lit "v135"))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v138"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v136")))])])])],
                                                        Ident («namespace».Short (implode (lit "v146")))]],
                                                Ident («namespace».Short (implode (lit "v143")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                              [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                  Let (some (implode (lit "v131")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_exp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v163")))],
                                                                    Ident («namespace».Short (implode (lit "v141")))],
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Ident («namespace».Short (implode (lit "v144")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v131"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Letrec")))))
                                                                [Ident («namespace».Short (implode (lit "v133"))),
                                                                  Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v129")))])]))]))))))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Tannot")))))
                                  [Ident («namespace».Short (implode (lit "v148"))),
                                    Ident («namespace».Short (implode (lit "v147")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lannot")))))
                                  [Ident («namespace».Short (implode (lit "v150"))),
                                    Ident («namespace».Short (implode (lit "v149")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                                  [Ident («namespace».Short (implode (lit "v152"))),
                                    Ident («namespace».Short (implode (lit "v151")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v158"))),
                                          Ident («namespace».Short (implode (lit "v157")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                                  Mat (Ident («namespace».Short (implode (lit "v155"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_lift_exp"))),
                                                            Ident («namespace».Short (implode (lit "v163")))],
                                                        Ident («namespace».Short (implode (lit "v164")))],
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v166")))],
                                            Ident («namespace».Short (implode (lit "v156")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Assert")))))
                                              [Ident («namespace».Short (implode (lit "v158"))),
                                                Ident («namespace».Short (implode (lit "v157")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])])])]))))),
      (implode (lit "source_lift_consts_lift_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lift_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))])]))]))]))))),
      (implode (lit "source_lift_consts_lift_pes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v16"))
                (Fun (implode (lit "v17"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v15")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lift_exp"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_bind_all"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_delete_all"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v14")))]],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_lift_pes"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])]))])))])])))))),
      (implode (lit "source_lift_consts_lift_funs"), implode (lit "v15"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v19"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v17")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Let (some (implode (lit "v8")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con none [Ident («namespace».Short (implode (lit "v9"))), Con none []]])
                                    (Let (some (implode (lit "v7")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Map"))
                                                  («namespace».Short (implode (lit "delete")))),
                                              Ident («namespace».Short (implode (lit "v16")))],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Let (some (implode (lit "v6")))
                                        (ast.If
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_tree_exp"))),
                                                  Ident («namespace».Short (implode (lit "v12")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lower_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))]))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v1")))])]))]))))])])])))))]
    (implode (lit "source_lift_consts_lift_funs"))

/- HOL4: <pretty text omitted: 104945 term nodes> -/
def source_lift_consts_lift_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_103 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_lift_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                          Pvar (implode (lit "v4"))],
                      ast.If
                        (Log Andalso
                          (Log Andalso
                            (Log Andalso (Ident («namespace».Short (implode (lit "v5"))))
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Con (some («namespace».Short (implode (lit "Liftvalues")))) []])
                                (Log Andalso
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "Liftfunctions")))) []])
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                      Ident («namespace».Short (implode (lit "v7")))]))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v12")))]))
                          (App (Arith ast.Not BoolT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_trivial"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                              Con (some («namespace».Short (implode (lit "Liftfunctions")))) []],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Lift"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_emit_value"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Lift"))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v4")))]]))]))))),
      (implode (lit "source_lift_consts_lower_exp"), implode (lit "v163"),
        Fun (implode (lit "v164"))
          (Fun (implode (lit "v165"))
            (Fun (implode (lit "v166"))
              (Fun (implode (lit "v167"))
                (Mat (Ident («namespace».Short (implode (lit "v167"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160")),
                          Pvar (implode (lit "v159"))],
                      Mat (Ident («namespace».Short (implode (lit "v162"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Ident («namespace».Short (implode (lit "v163")))],
                                                          Ident («namespace».Short (implode (lit "v164")))],
                                                      Ident («namespace».Short (implode (lit "v165")))],
                                                  Ident («namespace».Short (implode (lit "v166")))],
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Raise")))))
                                              [Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Handle")))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                  Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                Ident («namespace».Short (implode (lit "v15")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v19"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Ident («namespace».Short (implode (lit "v19")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Let (some (implode (lit "v22")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_lift_exps"))),
                                                  Ident («namespace».Short (implode (lit "v163")))],
                                              Ident («namespace».Short (implode (lit "v164")))],
                                          Ident («namespace».Short (implode (lit "v165")))],
                                      Ident («namespace».Short (implode (lit "v166")))],
                                  Ident («namespace».Short (implode (lit "v159")))])
                              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v20")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v25"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_rename_var"))),
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v25")))]],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v30")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                                  Ident («namespace».Short (implode (lit "v164")))],
                                              Con none [Ident («namespace».Short (implode (lit "v36"))), Con none []]])
                                          (Let (some (implode (lit "v29")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v36")))])
                                            (Let (some (implode (lit "v28")))
                                              (ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_tree_exp"))),
                                                        Ident («namespace».Short (implode (lit "v34")))]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lower_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))]))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Fun")))))
                                                          [Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v27")))],
                                                        Ident («namespace».Short (implode (lit "v26")))])])))),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Fun")))))
                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                            Let (some (implode (lit "v40")))
                              (ast.If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_allow_lift"))),
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Ident («namespace».Short (implode (lit "v163"))))
                                (Con (some («namespace».Short (implode (lit "Keepvalue")))) []))
                              (Let (some (implode (lit "v39")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v164")))],
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v159")))])
                                (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                  [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v37")))])]))),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Log")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Log")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                        Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_lift_exp"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v163")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v164")))],
                                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                                Ident («namespace».Short (implode (lit "v46")))],
                                                            Ident («namespace».Short (implode (lit "v52")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Log")))))
                                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                                      Ident («namespace».Short (implode (lit "v47"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v43")))])]))])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Log")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56"))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v166")))])])])]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v77"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v77"))),
                                                      Ident («namespace».Short (implode (lit "v76"))),
                                                      Ident («namespace».Short (implode (lit "v75")))],
                                                  Ident («namespace».Short (implode (lit "v166")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Let (some (implode (lit "v66")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v74")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                            Let (some (implode (lit "v63")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v64")))],
                                                                  Ident («namespace».Short (implode (lit "v72")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v62")),
                                                                        Pvar (implode (lit "v61"))],
                                                                    Let (some (implode (lit "v60")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_lift_consts_lift_exp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v164")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v165")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v61")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v70")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v60"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v59")),
                                                                                Pvar (implode (lit "v58"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "If")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v65"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v62"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58")))])]))]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Ident («namespace».Short (implode (lit "v77"))),
                                                            Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Ident («namespace».Short (implode (lit "v87"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                  Let (some (implode (lit "v83")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v85")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Let (some (implode (lit "v80")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v81")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v86")))]],
                                                Ident («namespace».Short (implode (lit "v84")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                              [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Ident («namespace».Short (implode (lit "v79")))],
                                                      Ident («namespace».Short (implode (lit "v78")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Let")))))
                                        [Ident («namespace».Short (implode (lit "v119"))),
                                          Ident («namespace».Short (implode (lit "v118"))),
                                          Ident («namespace».Short (implode (lit "v117")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                Ident («namespace».Short (implode (lit "v118"))),
                                                Ident («namespace».Short (implode (lit "v117")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Let (some (implode (lit "v93")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Let (some (implode (lit "v90")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                                  Ident («namespace».Short (implode (lit "v114")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v89")),
                                                                        Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Let")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v89")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v88")))])]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v109"))],
                                                    Let (some (implode (lit "v108")))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_tree_exp"))),
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Let (some (implode (lit "v107")))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_tree_fvs"))),
                                                            Ident («namespace».Short (implode (lit "v116")))])
                                                        (ast.If
                                                          (Log Andalso
                                                            (Log Andalso
                                                              (App (Arith ast.Not BoolT)
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "v163"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Keepvalue"))))
                                                                        []]])
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_is_fun"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))]))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "from_cakeprog_mlmap_disjoint"))),
                                                                    Ident («namespace».Short (implode (lit "v107")))],
                                                                Ident («namespace».Short (implode (lit "v164")))]))
                                                          (Let (some (implode (lit "v100")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lower_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v99")),
                                                                      Pvar (implode (lit "v98"))],
                                                                  Let (some (implode (lit "v97")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_choose_name"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v164")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v98")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v97"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v96")),
                                                                              Pvar (implode (lit "v95"))],
                                                                          Let (some (implode (lit "v94")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_lift_consts_emit_dec"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Dlet")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Nolocs")))))
                                                                                          [],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pvar")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v99")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95")))])
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_lift_consts_lift_exp"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v163")))],
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Map"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "delete")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v164")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109")))]],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "fupdate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v165")))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v96")))]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v94")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v114")))]))]))]))
                                                          (Let (some (implode (lit "v106")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v105")),
                                                                      Pvar (implode (lit "v104"))],
                                                                  Let (some (implode (lit "v103")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_lift_consts_lift_exp"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v163")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "fupdate"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v164")))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            Con none []]]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Map"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "delete")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v165")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v104")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v114")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v103"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v102")),
                                                                              Pvar (implode (lit "v101"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Let")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v109")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v105"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v101")))])]))])))))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v110"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Letrec")))))
                                        [Ident («namespace».Short (implode (lit "v146"))),
                                          Ident («namespace».Short (implode (lit "v145")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                  Let (some (implode (lit "v142")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v146")))])
                                    (ast.If
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "v163"))),
                                                Con (some («namespace».Short (implode (lit "Keepvalue")))) []]])
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                                Ident («namespace».Short (implode (lit "v161")))],
                                            Ident («namespace».Short (implode (lit "v164")))]))
                                      (Let (some (implode (lit "v128")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_choose_names"))),
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v166")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v128"))))
                                          [(Pcon none [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                                              Let (some (implode (lit "v125")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                                                        Ident («namespace».Short (implode (lit "v165")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v142"))),
                                                            Ident («namespace».Short (implode (lit "v127")))]]])
                                                (Let (some (implode (lit "v124")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_delete_all"))),
                                                          Ident («namespace».Short (implode (lit "v142")))],
                                                      Ident («namespace».Short (implode (lit "v164")))])
                                                  (Let (some (implode (lit "v123")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_funs"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_bind_all"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v142")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))]],
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "zip")))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "o"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v146")))]]]],
                                                        Ident («namespace».Short (implode (lit "v143")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                                          Let (some (implode (lit "v120")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_emit_dec"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Dletrec")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Nolocs")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))]],
                                                                Ident («namespace».Short (implode (lit "v121")))])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v125")))],
                                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v144")))]))]))))]))
                                      (Let (some (implode (lit "v141")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v164")))])
                                        (Let (some (implode (lit "v140")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v165")))])
                                          (Let (some (implode (lit "v134")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_lift_funs"))),
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v140")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Fun (implode (lit "v139"))
                                                              (Mat (Ident («namespace».Short (implode (lit "v139"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v138")),
                                                                        Pvar (implode (lit "v137"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v137"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v136")),
                                                                              Pvar (implode (lit "v135"))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v138"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v136")))])])])],
                                                        Ident («namespace».Short (implode (lit "v146")))]],
                                                Ident («namespace».Short (implode (lit "v143")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                              [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                  Let (some (implode (lit "v131")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_exp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v163")))],
                                                                    Ident («namespace».Short (implode (lit "v141")))],
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Ident («namespace».Short (implode (lit "v144")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v131"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Letrec")))))
                                                                [Ident («namespace».Short (implode (lit "v133"))),
                                                                  Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v129")))])]))]))))))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Tannot")))))
                                  [Ident («namespace».Short (implode (lit "v148"))),
                                    Ident («namespace».Short (implode (lit "v147")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lannot")))))
                                  [Ident («namespace».Short (implode (lit "v150"))),
                                    Ident («namespace».Short (implode (lit "v149")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                                  [Ident («namespace».Short (implode (lit "v152"))),
                                    Ident («namespace».Short (implode (lit "v151")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v158"))),
                                          Ident («namespace».Short (implode (lit "v157")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                                  Mat (Ident («namespace».Short (implode (lit "v155"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_lift_exp"))),
                                                            Ident («namespace».Short (implode (lit "v163")))],
                                                        Ident («namespace».Short (implode (lit "v164")))],
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v166")))],
                                            Ident («namespace».Short (implode (lit "v156")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Assert")))))
                                              [Ident («namespace».Short (implode (lit "v158"))),
                                                Ident («namespace».Short (implode (lit "v157")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])])])]))))),
      (implode (lit "source_lift_consts_lift_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lift_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))])]))]))]))))),
      (implode (lit "source_lift_consts_lift_pes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v16"))
                (Fun (implode (lit "v17"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v15")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lift_exp"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_bind_all"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_delete_all"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v14")))]],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_lift_pes"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])]))])))])])))))),
      (implode (lit "source_lift_consts_lift_funs"), implode (lit "v15"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v19"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v17")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Let (some (implode (lit "v8")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con none [Ident («namespace».Short (implode (lit "v9"))), Con none []]])
                                    (Let (some (implode (lit "v7")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Map"))
                                                  («namespace».Short (implode (lit "delete")))),
                                              Ident («namespace».Short (implode (lit "v16")))],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Let (some (implode (lit "v6")))
                                        (ast.If
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_tree_exp"))),
                                                  Ident («namespace».Short (implode (lit "v12")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lower_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))]))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v1")))])]))]))))])])])))))]
    (implode (lit "source_lift_consts_lift_pes"))

/- HOL4: <pretty text omitted: 104965 term nodes> -/
def source_lift_consts_lower_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_103 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_lift_exp"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                          Pvar (implode (lit "v4"))],
                      ast.If
                        (Log Andalso
                          (Log Andalso
                            (Log Andalso (Ident («namespace».Short (implode (lit "v5"))))
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Con (some («namespace».Short (implode (lit "Liftvalues")))) []])
                                (Log Andalso
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "Liftfunctions")))) []])
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                      Ident («namespace».Short (implode (lit "v7")))]))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v12")))]))
                          (App (Arith ast.Not BoolT)
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_lift_consts_is_trivial"))),
                                  Ident («namespace».Short (implode (lit "v7")))]]))
                        (Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                              Con (some («namespace».Short (implode (lit "Liftfunctions")))) []],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Lift"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))]])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_emit_value"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])]))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lower_exp"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Lift"))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v4")))]]))]))))),
      (implode (lit "source_lift_consts_lower_exp"), implode (lit "v163"),
        Fun (implode (lit "v164"))
          (Fun (implode (lit "v165"))
            (Fun (implode (lit "v166"))
              (Fun (implode (lit "v167"))
                (Mat (Ident («namespace».Short (implode (lit "v167"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lift"))))
                        [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160")),
                          Pvar (implode (lit "v159"))],
                      Mat (Ident («namespace».Short (implode (lit "v162"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Ident («namespace».Short (implode (lit "v163")))],
                                                          Ident («namespace».Short (implode (lit "v164")))],
                                                      Ident («namespace».Short (implode (lit "v165")))],
                                                  Ident («namespace».Short (implode (lit "v166")))],
                                              Ident («namespace».Short (implode (lit "v7")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Raise")))))
                                              [Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Handle")))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                  Let (some (implode (lit "v14")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Let (some (implode (lit "v11")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v17")))]],
                                                Ident («namespace».Short (implode (lit "v15")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Handle")))))
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v19"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Ident («namespace».Short (implode (lit "v19")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Let (some (implode (lit "v22")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_lift_exps"))),
                                                  Ident («namespace».Short (implode (lit "v163")))],
                                              Ident («namespace».Short (implode (lit "v164")))],
                                          Ident («namespace».Short (implode (lit "v165")))],
                                      Ident («namespace».Short (implode (lit "v166")))],
                                  Ident («namespace».Short (implode (lit "v159")))])
                              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v20")))])])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v25"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_rename_var"))),
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v25")))]],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Let (some (implode (lit "v30")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "fupdate"))),
                                                  Ident («namespace».Short (implode (lit "v164")))],
                                              Con none [Ident («namespace».Short (implode (lit "v36"))), Con none []]])
                                          (Let (some (implode (lit "v29")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "Map"))
                                                        («namespace».Short (implode (lit "delete")))),
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v36")))])
                                            (Let (some (implode (lit "v28")))
                                              (ast.If
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_tree_exp"))),
                                                        Ident («namespace».Short (implode (lit "v34")))]])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lower_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Short
                                                                          (implode (lit "Liftvalues"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v34")))]))
                                              (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Fun")))))
                                                          [Ident («namespace».Short (implode (lit "v36"))),
                                                            Ident («namespace».Short (implode (lit "v27")))],
                                                        Ident («namespace».Short (implode (lit "v26")))])])))),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Fun")))))
                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                            Let (some (implode (lit "v40")))
                              (ast.If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_lift_consts_allow_lift"))),
                                        Ident («namespace».Short (implode (lit "v42")))],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Ident («namespace».Short (implode (lit "v163"))))
                                (Con (some («namespace».Short (implode (lit "Keepvalue")))) []))
                              (Let (some (implode (lit "v39")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v40")))],
                                                Ident («namespace».Short (implode (lit "v164")))],
                                            Ident («namespace».Short (implode (lit "v165")))],
                                        Ident («namespace».Short (implode (lit "v166")))],
                                    Ident («namespace».Short (implode (lit "v159")))])
                                (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                  [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v37")))])]))),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Log")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Log")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                        Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_exp"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    Ident («namespace».Short (implode (lit "v54")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "source_lift_consts_lift_exp"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v163")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v164")))],
                                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                                Ident («namespace».Short (implode (lit "v46")))],
                                                            Ident («namespace».Short (implode (lit "v52")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Log")))))
                                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                                      Ident («namespace».Short (implode (lit "v47"))),
                                                                      Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v43")))])]))])),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Log")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56"))),
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v166")))])])])]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v77"))),
                                          Ident («namespace».Short (implode (lit "v76"))),
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Mat (Ident («namespace».Short (implode (lit "v73"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Ident («namespace».Short (implode (lit "v77"))),
                                                Ident («namespace».Short (implode (lit "v76"))),
                                                Ident («namespace».Short (implode (lit "v75")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v77"))),
                                                      Ident («namespace».Short (implode (lit "v76"))),
                                                      Ident («namespace».Short (implode (lit "v75")))],
                                                  Ident («namespace».Short (implode (lit "v166")))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                              Mat (Ident («namespace».Short (implode (lit "v69"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Let (some (implode (lit "v66")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v74")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                            Let (some (implode (lit "v63")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v64")))],
                                                                  Ident («namespace».Short (implode (lit "v72")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v62")),
                                                                        Pvar (implode (lit "v61"))],
                                                                    Let (some (implode (lit "v60")))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "source_lift_consts_lift_exp"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))],
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v164")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v165")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v61")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v70")))])
                                                                      (Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v60"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v59")),
                                                                                Pvar (implode (lit "v58"))],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "If")))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v65"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v62"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v59")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58")))])]))]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Ident («namespace».Short (implode (lit "v77"))),
                                                            Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Mat")))))
                                        [Ident («namespace».Short (implode (lit "v87"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                  Let (some (implode (lit "v83")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_lift_consts_lift_exp"))),
                                                        Ident («namespace».Short (implode (lit "v163")))],
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v165")))],
                                            Ident («namespace».Short (implode (lit "v166")))],
                                        Ident («namespace».Short (implode (lit "v85")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v83"))))
                                      [(Pcon none [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                                          Let (some (implode (lit "v80")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_pes"))),
                                                                    Ident («namespace».Short (implode (lit "v163")))],
                                                                Ident («namespace».Short (implode (lit "v164")))],
                                                            Ident («namespace».Short (implode (lit "v165")))],
                                                        Ident («namespace».Short (implode (lit "v81")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        Ident («namespace».Short (implode (lit "v86")))]],
                                                Ident («namespace».Short (implode (lit "v84")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v80"))))
                                              [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Mat")))))
                                                        [Ident («namespace».Short (implode (lit "v82"))),
                                                          Ident («namespace».Short (implode (lit "v79")))],
                                                      Ident («namespace».Short (implode (lit "v78")))])]))]))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Let")))))
                                        [Ident («namespace».Short (implode (lit "v119"))),
                                          Ident («namespace».Short (implode (lit "v118"))),
                                          Ident («namespace».Short (implode (lit "v117")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                  Mat (Ident («namespace».Short (implode (lit "v115"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                Ident («namespace».Short (implode (lit "v118"))),
                                                Ident («namespace».Short (implode (lit "v117")))],
                                            Ident («namespace».Short (implode (lit "v166")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Let (some (implode (lit "v93")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "source_lift_consts_lift_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v163")))],
                                                                      Ident («namespace».Short (implode (lit "v164")))],
                                                                  Ident («namespace».Short (implode (lit "v165")))],
                                                              Ident («namespace».Short (implode (lit "v166")))],
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                                            Let (some (implode (lit "v90")))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "source_lift_consts_lift_exp"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v163")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v164")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v165")))],
                                                                      Ident («namespace».Short (implode (lit "v91")))],
                                                                  Ident («namespace».Short (implode (lit "v114")))])
                                                              (Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v89")),
                                                                        Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Let")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v92"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v89")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v88")))])]))])),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v109"))],
                                                    Let (some (implode (lit "v108")))
                                                      (App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_tree_exp"))),
                                                          Ident («namespace».Short (implode (lit "v116")))])
                                                      (Let (some (implode (lit "v107")))
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_tree_fvs"))),
                                                            Ident («namespace».Short (implode (lit "v116")))])
                                                        (ast.If
                                                          (Log Andalso
                                                            (Log Andalso
                                                              (App (Arith ast.Not BoolT)
                                                                [App Equality
                                                                    [Ident («namespace».Short (implode (lit "v163"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "Keepvalue"))))
                                                                        []]])
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_is_fun"))),
                                                                  Ident («namespace».Short (implode (lit "v108")))]))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "from_cakeprog_mlmap_disjoint"))),
                                                                    Ident («namespace».Short (implode (lit "v107")))],
                                                                Ident («namespace».Short (implode (lit "v164")))]))
                                                          (Let (some (implode (lit "v100")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lower_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v99")),
                                                                      Pvar (implode (lit "v98"))],
                                                                  Let (some (implode (lit "v97")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_choose_name"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v164")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v98")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v97"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v96")),
                                                                              Pvar (implode (lit "v95"))],
                                                                          Let (some (implode (lit "v94")))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "source_lift_consts_emit_dec"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Dlet")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Nolocs")))))
                                                                                          [],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Pvar")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v99")))]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95")))])
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_lift_consts_lift_exp"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v163")))],
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Map"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "delete")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v164")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109")))]],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "fupdate"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v165")))],
                                                                                            Con none
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v109"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v96")))]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v94")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v114")))]))]))]))
                                                          (Let (some (implode (lit "v106")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v164")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v165")))],
                                                                    Ident («namespace».Short (implode (lit "v166")))],
                                                                Ident («namespace».Short (implode (lit "v116")))])
                                                            (Mat (Ident («namespace».Short (implode (lit "v106"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v105")),
                                                                      Pvar (implode (lit "v104"))],
                                                                  Let (some (implode (lit "v103")))
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "source_lift_consts_lift_exp"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v163")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "fupdate"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v164")))],
                                                                                        Con none
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v109"))),
                                                                                            Con none []]]],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Map"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "delete")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v165")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v109")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v104")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v114")))])
                                                                    (Mat
                                                                      (Ident («namespace».Short (implode (lit "v103"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v102")),
                                                                              Pvar (implode (lit "v101"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Let")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v109")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v105"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v102")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v101")))])]))])))))]),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                              Mat (Ident («namespace».Short (implode (lit "v119"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v110"))],
                                                    Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v118"))),
                                                            Ident («namespace».Short (implode (lit "v117")))],
                                                        Ident («namespace».Short (implode (lit "v166")))])])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Letrec")))))
                                        [Ident («namespace».Short (implode (lit "v146"))),
                                          Ident («namespace».Short (implode (lit "v145")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                  Let (some (implode (lit "v142")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v146")))])
                                    (ast.If
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App Equality
                                              [Ident («namespace».Short (implode (lit "v163"))),
                                                Con (some («namespace».Short (implode (lit "Keepvalue")))) []]])
                                        (App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "from_cakeprog_mlmap_disjoint"))),
                                                Ident («namespace».Short (implode (lit "v161")))],
                                            Ident («namespace».Short (implode (lit "v164")))]))
                                      (Let (some (implode (lit "v128")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_choose_names"))),
                                                    Ident («namespace».Short (implode (lit "v164")))],
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v166")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v128"))))
                                          [(Pcon none [Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                                              Let (some (implode (lit "v125")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                                                        Ident («namespace».Short (implode (lit "v165")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "zip")))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v142"))),
                                                            Ident («namespace».Short (implode (lit "v127")))]]])
                                                (Let (some (implode (lit "v124")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_delete_all"))),
                                                          Ident («namespace».Short (implode (lit "v142")))],
                                                      Ident («namespace».Short (implode (lit "v164")))])
                                                  (Let (some (implode (lit "v123")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_funs"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_bind_all"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v142")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))]],
                                                                    Ident («namespace».Short (implode (lit "v125")))],
                                                                Ident («namespace».Short (implode (lit "v126")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "zip")))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v127"))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "map")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "o"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "fst")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "snd")))]],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v146")))]]]],
                                                        Ident («namespace».Short (implode (lit "v143")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v123"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121"))],
                                                          Let (some (implode (lit "v120")))
                                                            (App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_emit_dec"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Dletrec")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Nolocs")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))]],
                                                                Ident («namespace».Short (implode (lit "v121")))])
                                                            (App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "source_lift_consts_lift_exp"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v163")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v124")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v125")))],
                                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "v144")))]))]))))]))
                                      (Let (some (implode (lit "v141")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_lift_consts_bind_all"))),
                                                Ident («namespace».Short (implode (lit "v142")))],
                                            Ident («namespace».Short (implode (lit "v164")))])
                                        (Let (some (implode (lit "v140")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_delete_all"))),
                                                  Ident («namespace».Short (implode (lit "v142")))],
                                              Ident («namespace».Short (implode (lit "v165")))])
                                          (Let (some (implode (lit "v134")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "source_lift_consts_lift_funs"))),
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v140")))],
                                                        Ident («namespace».Short (implode (lit "v166")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Fun (implode (lit "v139"))
                                                              (Mat (Ident («namespace».Short (implode (lit "v139"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v138")),
                                                                        Pvar (implode (lit "v137"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v137"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v136")),
                                                                              Pvar (implode (lit "v135"))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v138"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v136")))])])])],
                                                        Ident («namespace».Short (implode (lit "v146")))]],
                                                Ident («namespace».Short (implode (lit "v143")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v134"))))
                                              [(Pcon none [Pvar (implode (lit "v133")), Pvar (implode (lit "v132"))],
                                                  Let (some (implode (lit "v131")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "source_lift_consts_lift_exp"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v163")))],
                                                                    Ident («namespace».Short (implode (lit "v141")))],
                                                                Ident («namespace».Short (implode (lit "v140")))],
                                                            Ident («namespace».Short (implode (lit "v132")))],
                                                        Ident («namespace».Short (implode (lit "v144")))])
                                                    (Mat (Ident («namespace».Short (implode (lit "v131"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Letrec")))))
                                                                [Ident («namespace».Short (implode (lit "v133"))),
                                                                  Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v129")))])]))]))))))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v148")), Pvar (implode (lit "v147"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Tannot")))))
                                  [Ident («namespace».Short (implode (lit "v148"))),
                                    Ident («namespace».Short (implode (lit "v147")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lannot")))))
                                  [Ident («namespace».Short (implode (lit "v150"))),
                                    Ident («namespace».Short (implode (lit "v149")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                                  [Ident («namespace».Short (implode (lit "v152"))),
                                    Ident («namespace».Short (implode (lit "v151")))],
                                Ident («namespace».Short (implode (lit "v166")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v158")), Pvar (implode (lit "v157"))],
                            Mat (Ident («namespace».Short (implode (lit "v159"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Assert")))))
                                        [Ident («namespace».Short (implode (lit "v158"))),
                                          Ident («namespace».Short (implode (lit "v157")))],
                                      Ident («namespace».Short (implode (lit "v166")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                                  Mat (Ident («namespace».Short (implode (lit "v155"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "source_lift_consts_lift_exp"))),
                                                            Ident («namespace».Short (implode (lit "v163")))],
                                                        Ident («namespace».Short (implode (lit "v164")))],
                                                    Ident («namespace».Short (implode (lit "v165")))],
                                                Ident («namespace».Short (implode (lit "v166")))],
                                            Ident («namespace».Short (implode (lit "v156")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Assert")))))
                                              [Ident («namespace».Short (implode (lit "v158"))),
                                                Ident («namespace».Short (implode (lit "v157")))],
                                            Ident («namespace».Short (implode (lit "v166")))])])])])]))))),
      (implode (lit "source_lift_consts_lift_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_lift_consts_lift_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "source_lift_consts_lift_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))])]))]))]))))),
      (implode (lit "source_lift_consts_lift_pes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v16"))
                (Fun (implode (lit "v17"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Ident («namespace».Short (implode (lit "v15")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Let (some (implode (lit "v6")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_lift_exp"))),
                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_lift_consts_bind_all"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Ident («namespace».Short (implode (lit "v13")))]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_lift_consts_delete_all"))),
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v14")))]],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v9")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "source_lift_consts_lift_pes"))),
                                                                  Ident («namespace».Short (implode (lit "v12")))],
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v8")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v1")))])]))])))])])))))),
      (implode (lit "source_lift_consts_lift_funs"), implode (lit "v15"),
        Fun (implode (lit "v16"))
          (Fun (implode (lit "v17"))
            (Fun (implode (lit "v18"))
              (Fun (implode (lit "v19"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Ident («namespace».Short (implode (lit "v17")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  Let (some (implode (lit "v8")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate"))),
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Con none [Ident («namespace».Short (implode (lit "v9"))), Con none []]])
                                    (Let (some (implode (lit "v7")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Map"))
                                                  («namespace».Short (implode (lit "delete")))),
                                              Ident («namespace».Short (implode (lit "v16")))],
                                          Ident («namespace».Short (implode (lit "v9")))])
                                      (Let (some (implode (lit "v6")))
                                        (ast.If
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "source_lift_consts_is_fun"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_lift_consts_tree_exp"))),
                                                  Ident («namespace».Short (implode (lit "v12")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lower_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_lift_consts_lift_exp"))),
                                                              Con
                                                                (some («namespace».Short (implode (lit "Liftvalues"))))
                                                                []],
                                                          Ident («namespace».Short (implode (lit "v8")))],
                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Ident («namespace».Short (implode (lit "v12")))]))
                                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Let (some (implode (lit "v3")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "source_lift_consts_lift_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v16")))],
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v1")))])]))]))))])])])))))]
    (implode (lit "source_lift_consts_lower_exp"))

/- HOL4: from_cakeProg_env_104 =
  write «source_lift_consts_lift_exp» source_lift_consts_lift_exp_v
    (write «source_lift_consts_lower_exp» source_lift_consts_lower_exp_v
       (write «source_lift_consts_lift_exps» source_lift_consts_lift_exps_v
          (write «source_lift_consts_lift_pes» source_lift_consts_lift_pes_v
             (write «source_lift_consts_lift_funs» source_lift_consts_lift_funs_v from_cakeProg_env_103)))) -/
def from_cakeProg_env_104 : sem_env v :=
  write (implode (lit "source_lift_consts_lift_exp")) source_lift_consts_lift_exp_v
    (write (implode (lit "source_lift_consts_lower_exp")) source_lift_consts_lower_exp_v
      (write (implode (lit "source_lift_consts_lift_exps")) source_lift_consts_lift_exps_v
        (write (implode (lit "source_lift_consts_lift_pes")) source_lift_consts_lift_pes_v
          (write (implode (lit "source_lift_consts_lift_funs")) source_lift_consts_lift_funs_v from_cakeProg_env_103))))

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_lift_consts_str_empty_v : v := (HOL.Aux.specPick fun x => FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE str_empty x ∧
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
          (merge_env from_cakeProg_env_104 (merge_env from_flatProg_env_54 init_env))
          (Ident («namespace».Short (implode (lit "fempty"))))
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
        (no_change_refs (Ident («namespace».Short (implode (lit "fempty")))) → refs' = [])).val

/- HOL4: from_cakeProg_env_105 =
  write «source_lift_consts_str_empty» source_lift_consts_str_empty_v from_cakeProg_env_104 -/
def from_cakeProg_env_105 : sem_env v :=
  write (implode (lit "source_lift_consts_str_empty")) source_lift_consts_str_empty_v from_cakeProg_env_104

/- HOL4: source_lift_consts_tree_value_v =
  Closure (merge_env from_cakeProg_env_105 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Mat (Var (Short «v5»)) [(Pcon (SOME (Short «Lift»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_lift_consts_tree_value_v : v :=
  Closure (merge_env from_cakeProg_env_105 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Lift"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_cakeProg_env_106 =
  write «source_lift_consts_tree_value» source_lift_consts_tree_value_v from_cakeProg_env_105 -/
def from_cakeProg_env_106 : sem_env v :=
  write (implode (lit "source_lift_consts_tree_value")) source_lift_consts_tree_value_v from_cakeProg_env_105

/- HOL4: source_lift_consts_bump_v =
  Closure (merge_env from_cakeProg_env_106 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (If (App Opapp [App Opapp [Var (Long «String» (Short «isPrefix»)); Lit (StrLit «constant_»)]; Var (Short «v2»)])
          (App Opapp
             [App Opapp [Var (Short «max»); Var (Short «v1»)];
              App (Arith Add IntT) [App Strlen [Var (Short «v2»)]; Lit (IntLit 1)]]) (Var (Short «v1»)))) -/
def source_lift_consts_bump_v : v :=
  Closure (merge_env from_cakeProg_env_106 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (ast.If
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "isPrefix")))),
                ast.Lit (StrLit (implode (lit "constant_")))],
            Ident («namespace».Short (implode (lit "v2")))])
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "max"))), Ident («namespace».Short (implode (lit "v1")))],
            App (Arith ast.Add IntT)
              [App Strlen [Ident («namespace».Short (implode (lit "v2")))], ast.Lit (IntLit (int_of_num 1))]])
        (Ident («namespace».Short (implode (lit "v1"))))))

/- HOL4: from_cakeProg_env_107 = write «source_lift_consts_bump» source_lift_consts_bump_v from_cakeProg_env_106 -/
def from_cakeProg_env_107 : sem_env v :=
  write (implode (lit "source_lift_consts_bump")) source_lift_consts_bump_v from_cakeProg_env_106

/- HOL4: source_lift_consts_bump_all_v =
  Recclosure (merge_env from_cakeProg_env_107 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_bump_all»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «source_lift_consts_bump_all»); Var (Short «v1»)];
                App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v2»)]; Var (Short «v4»)]])]))]
    «source_lift_consts_bump_all» -/
def source_lift_consts_bump_all_v : v :=
  Recclosure (merge_env from_cakeProg_env_107 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_bump_all"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_all"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "source_lift_consts_bump_all"))

/- HOL4: from_cakeProg_env_108 = write «source_lift_consts_bump_all» source_lift_consts_bump_all_v from_cakeProg_env_107 -/
def from_cakeProg_env_108 : sem_env v :=
  write (implode (lit "source_lift_consts_bump_all")) source_lift_consts_bump_all_v from_cakeProg_env_107

/- HOL4: source_lift_consts_bump_pat_v =
  Recclosure (merge_env from_cakeProg_env_108 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_bump_pat»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Var (Short «v10»));
            (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v1»)]; Var (Short «v10»)]);
            (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Var (Short «v10»));
            (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pats»); Var (Short «v10»)]; Var (Short «v3»)]);
            (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)]; Var (Short «v5»)]);
            (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp
                  [Var (Short «source_lift_consts_bump_pat»);
                   App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v6»)]; Var (Short «v10»)]];
                Var (Short «v7»)]);
            (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)]; Var (Short «v9»)])]));
     («source_lift_consts_bump_pats»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «source_lift_consts_bump_pats»);
                   App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «source_lift_consts_bump_pat» -/
def source_lift_consts_bump_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_108 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_bump_pat"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                Ident («namespace».Short (implode (lit "v10")))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Pvar (implode (lit "v2"))],
                Ident («namespace».Short (implode (lit "v10")))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pats"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [Pvar (implode (lit "v5"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v9")))])])),
      (implode (lit "source_lift_consts_bump_pats"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pats"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "source_lift_consts_bump_pat"))

/- HOL4: source_lift_consts_bump_pats_v =
  Recclosure (merge_env from_cakeProg_env_108 (merge_env from_flatProg_env_54 init_env))
    [(«source_lift_consts_bump_pat»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Var (Short «v10»));
            (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v1»)]; Var (Short «v10»)]);
            (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Var (Short «v10»));
            (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pats»); Var (Short «v10»)]; Var (Short «v3»)]);
            (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)]; Var (Short «v5»)]);
            (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp
                  [Var (Short «source_lift_consts_bump_pat»);
                   App Opapp [App Opapp [Var (Short «source_lift_consts_bump»); Var (Short «v6»)]; Var (Short «v10»)]];
                Var (Short «v7»)]);
            (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
             App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v10»)]; Var (Short «v9»)])]));
     («source_lift_consts_bump_pats»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «source_lift_consts_bump_pats»);
                   App Opapp [App Opapp [Var (Short «source_lift_consts_bump_pat»); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «source_lift_consts_bump_pats» -/
def source_lift_consts_bump_pats_v : v :=
  Recclosure (merge_env from_cakeProg_env_108 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_lift_consts_bump_pat"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                Ident («namespace».Short (implode (lit "v10")))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v10")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Pvar (implode (lit "v2"))],
                Ident («namespace».Short (implode (lit "v10")))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pats"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [Pvar (implode (lit "v5"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v9")))])])),
      (implode (lit "source_lift_consts_bump_pats"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pats"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_lift_consts_bump_pat"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "source_lift_consts_bump_pats"))

/- HOL4: from_cakeProg_env_109 =
  write «source_lift_consts_bump_pat» source_lift_consts_bump_pat_v
    (write «source_lift_consts_bump_pats» source_lift_consts_bump_pats_v from_cakeProg_env_108) -/
def from_cakeProg_env_109 : sem_env v :=
  write (implode (lit "source_lift_consts_bump_pat")) source_lift_consts_bump_pat_v
    (write (implode (lit "source_lift_consts_bump_pats")) source_lift_consts_bump_pats_v from_cakeProg_env_108)

end from_cakeProg
