import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg3
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace inferProg
open HOL
open AstProg (LOCS_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit Strcat Test arith exp locs lop op opb pat prim_type test)
open from_labProg (NAMESPACE_NAMESPACE_TYPE)
open infer (inf_env infer_st loc_err_info start_type_id)
open infer_t (Infer_Tapp Infer_Tuvar Infer_Tvar_db infer_t)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open parserProg (parserProg_env_132)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open std_prelude (OPTION_TYPE)
open typeSystem (Tapp Tarray_num Tbool_num Tchar_num Tdouble_num Texn_num Tfn_num Tint_num Tlist_num Tref_num Tstring_num Ttup_num Tvar Tvar_db Tvector_num Tword64_num Tword8_num Tword8array_num t)
open unify (t_wfs)

/- HOL4: infer_shapes_v =
  Recclosure (merge_env inferProg_env_87 (merge_env parserProg_env_132 init_env))
    [(«infer_shape»,«v26»,
      Fun «v27»
        (Fun «v28»
           (Fun «v29»
              (Fun «v25»
                 (Mat (Var (Short «v28»))
                    [(Pcon (SOME (Long «Ast» (Short «Anya»))) [],
                      Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v25»)]);
                     (Pcon (SOME (Long «Ast» (Short «Prima»))) [Pvar «v1»],
                      App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «add_constraint»); Var (Short «v26»)]; Var (Short «v29»)];
                            Con (SOME (Short «Infer_tapp»))
                              [Con (SOME (Short «[]»)) []; App Opapp [Var (Short «t_num_of»); Var (Short «v1»)]]];
                         Var (Short «v25»)]);
                     (Pcon (SOME (Long «Ast» (Short «Consa»))) [Pvar «v6»],
                      Mat
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v26»)]; Var (Short «v27»)];
                               Con (SOME (Long «Ast» (Short «Pcon»)))
                                 [Con (SOME (Short «Some»)) [Var (Short «v6»)];
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «from_bvlProg» (Short «rich_list_replicate_4»));
                                        App Opapp
                                          [App Opapp [Var (Short «ienv_con_arity»); Var (Short «v27»)];
                                           Var (Short «v6»)]]; Con (SOME (Long «Ast» (Short «Pany»))) []]]];
                            Var (Short «v25»)])
                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                          Mat (Var (Short «v5»))
                            [(Pcon (SOME (Short «M_success»)) [Pvar «v2»],
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «add_constraint»); Var (Short «v26»)]; Var (Short «v29»)];
                                    App Opapp [Var (Short «fst»); Var (Short «v2»)]]; Var (Short «v4»)]);
                             (Pcon (SOME (Short «M_failure»)) [Pvar «v3»],
                              Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v3»)]; Var (Short «v4»)])])]);
                     (Pcon (SOME (Long «Ast» (Short «Tuplea»))) [Pvar «v15»],
                      Mat
                        (App Opapp
                           [App Opapp
                              [Var (Short «n_fresh_uvar»);
                               App Opapp [Var (Long «List» (Short «length»)); Var (Short «v15»)]]; Var (Short «v25»)])
                        [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                          Mat (Var (Short «v14»))
                            [(Pcon (SOME (Short «M_success»)) [Pvar «v11»],
                              Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «add_constraint»); Var (Short «v26»)];
                                          Var (Short «v29»)];
                                       Con (SOME (Short «Infer_tapp»)) [Var (Short «v11»); Var (Short «ttup_num»)]];
                                    Var (Short «v13»)])
                                [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                  Mat (Var (Short «v10»))
                                    [(Pcon (SOME (Short «M_success»)) [Pvar «v7»],
                                      App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «infer_shapes»); Var (Short «v26»)];
                                                  Var (Short «v27»)]; Var (Short «v15»)]; Var (Short «v11»)];
                                         Var (Short «v9»)]);
                                     (Pcon (SOME (Short «M_failure»)) [Pvar «v8»],
                                      Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v8»)]; Var (Short «v9»)])])]);
                             (Pcon (SOME (Short «M_failure»)) [Pvar «v12»],
                              Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v12»)]; Var (Short «v13»)])])]);
                     (Pcon (SOME (Long «Ast» (Short «Lista»))) [Pvar «v24»],
                      Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v25»)])
                        [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                          Mat (Var (Short «v23»))
                            [(Pcon (SOME (Short «M_success»)) [Pvar «v20»],
                              Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «add_constraint»); Var (Short «v26»)];
                                          Var (Short «v29»)];
                                       Con (SOME (Short «Infer_tapp»))
                                         [Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []];
                                          Var (Short «tlist_num»)]]; Var (Short «v22»)])
                                [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                  Mat (Var (Short «v19»))
                                    [(Pcon (SOME (Short «M_success»)) [Pvar «v16»],
                                      App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «infer_shape»); Var (Short «v26»)];
                                                  Var (Short «v27»)]; Var (Short «v24»)]; Var (Short «v20»)];
                                         Var (Short «v18»)]);
                                     (Pcon (SOME (Short «M_failure»)) [Pvar «v17»],
                                      Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v17»)]; Var (Short «v18»)])])]);
                             (Pcon (SOME (Short «M_failure»)) [Pvar «v21»],
                              Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v21»)]; Var (Short «v22»)])])])])))));
     («infer_shapes»,«v12»,
      Fun «v13»
        (Fun «v14»
           (Fun «v15»
              (Fun «v11»
                 (Mat (Var (Short «v14»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Mat (Var (Short «v15»))
                        [(Pcon (SOME (Short «[]»)) [],
                          Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v11»)]);
                         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                          Con NONE
                            [Con (SOME (Short «M_failure»))
                               [Con NONE
                                  [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v12»)];
                                   Lit (StrLit «Shape assertion arity mismatch»)]]; Var (Short «v11»)])]);
                     (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                      Mat (Var (Short «v15»))
                        [(Pcon (SOME (Short «[]»)) [],
                          Con NONE
                            [Con (SOME (Short «M_failure»))
                               [Con NONE
                                  [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v12»)];
                                   Lit (StrLit «Shape assertion arity mismatch»)]]; Var (Short «v11»)]);
                         (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                          Mat
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «infer_shape»); Var (Short «v12»)]; Var (Short «v13»)];
                                      Var (Short «v10»)]; Var (Short «v8»)]; Var (Short «v11»)])
                            [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                              Mat (Var (Short «v6»))
                                [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «infer_shapes»); Var (Short «v12»)];
                                              Var (Short «v13»)]; Var (Short «v9»)]; Var (Short «v7»)];
                                     Var (Short «v5»)]);
                                 (Pcon (SOME (Short «M_failure»)) [Pvar «v4»],
                                  Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v4»)]; Var (Short «v5»)])])])])])))))]
    «infer_shapes» -/
def infer_shapes_v : v :=
  Recclosure (merge_env inferProg_env_87 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_shape"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Fun (implode (lit "v28"))
            (Fun (implode (lit "v29"))
              (Fun (implode (lit "v25"))
                (Mat (Ident («namespace».Short (implode (lit "v28"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Anya"))))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                          Ident («namespace».Short (implode (lit "v25")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Prima")))))
                        [Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "add_constraint"))),
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Ident («namespace».Short (implode (lit "v29")))],
                              Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "t_num_of"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]],
                          Ident («namespace».Short (implode (lit "v25")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Consa")))))
                        [Pvar (implode (lit "v6"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "infer_p"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v6")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_bvlProg"))
                                                («namespace».Short (implode (lit "rich_list_replicate_4")))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "ienv_con_arity"))),
                                                    Ident («namespace».Short (implode (lit "v27")))],
                                                Ident («namespace».Short (implode (lit "v6")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Pany")))))
                                          []]]],
                            Ident («namespace».Short (implode (lit "v25")))])
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v2"))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                  Ident («namespace».Short (implode (lit "v26")))],
                                              Ident («namespace».Short (implode (lit "v29")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "fst"))),
                                              Ident («namespace».Short (implode (lit "v2")))]],
                                      Ident («namespace».Short (implode (lit "v4")))]),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v3"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v4")))])])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tuplea")))))
                        [Pvar (implode (lit "v15"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v15")))]],
                            Ident («namespace».Short (implode (lit "v25")))])
                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Mat (Ident («namespace».Short (implode (lit "v14"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                    [Pvar (implode (lit "v11"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                Ident («namespace».Short (implode (lit "v29")))],
                                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                              [Ident («namespace».Short (implode (lit "v11"))),
                                                Ident («namespace».Short (implode (lit "ttup_num")))]],
                                        Ident («namespace».Short (implode (lit "v13")))])
                                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                [Pvar (implode (lit "v7"))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "infer_shapes"))),
                                                                  Ident («namespace».Short (implode (lit "v26")))],
                                                              Ident («namespace».Short (implode (lit "v27")))],
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Ident («namespace».Short (implode (lit "v9")))]),
                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                [Pvar (implode (lit "v8"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Ident («namespace».Short (implode (lit "v8")))],
                                                  Ident («namespace».Short (implode (lit "v9")))])])]),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v12"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v13")))])])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lista")))))
                        [Pvar (implode (lit "v24"))],
                      Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                            Ident («namespace».Short (implode (lit "v25")))])
                        [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                            Mat (Ident («namespace».Short (implode (lit "v23"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                    [Pvar (implode (lit "v20"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                Ident («namespace».Short (implode (lit "v29")))],
                                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v20"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Ident («namespace».Short (implode (lit "tlist_num")))]],
                                        Ident («namespace».Short (implode (lit "v22")))])
                                    [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                        Mat (Ident («namespace».Short (implode (lit "v19"))))
                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                [Pvar (implode (lit "v16"))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "infer_shape"))),
                                                                  Ident («namespace».Short (implode (lit "v26")))],
                                                              Ident («namespace».Short (implode (lit "v27")))],
                                                          Ident («namespace».Short (implode (lit "v24")))],
                                                      Ident («namespace».Short (implode (lit "v20")))],
                                                  Ident («namespace».Short (implode (lit "v18")))]),
                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                [Pvar (implode (lit "v17"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Ident («namespace».Short (implode (lit "v17")))],
                                                  Ident («namespace».Short (implode (lit "v18")))])])]),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v21"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Ident («namespace».Short (implode (lit "v21")))],
                                      Ident («namespace».Short (implode (lit "v22")))])])])]))))),
      (implode (lit "infer_shapes"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v11"))
                (Mat (Ident («namespace».Short (implode (lit "v14"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                                Ident («namespace».Short (implode (lit "v11")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Lit (StrLit (implode (lit "Shape assertion arity mismatch")))]],
                                Ident («namespace».Short (implode (lit "v11")))])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con none
                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Lit (StrLit (implode (lit "Shape assertion arity mismatch")))]],
                                Ident («namespace».Short (implode (lit "v11")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "infer_shape"))),
                                                  Ident («namespace».Short (implode (lit "v12")))],
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v11")))])
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                          [Pvar (implode (lit "v3"))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "infer_shapes"))),
                                                            Ident («namespace».Short (implode (lit "v12")))],
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v5")))]),
                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                          [Pvar (implode (lit "v4"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                              [Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v5")))])])])])])))))]
    (implode (lit "infer_shapes"))

/- HOL4: inferProg_env_88 = write «infer_shape» infer_shape_v (write «infer_shapes» infer_shapes_v inferProg_env_87) -/
def inferProg_env_88 : sem_env v :=
  write (implode (lit "infer_shape")) infer_shape_v
    (write (implode (lit "infer_shapes")) infer_shapes_v inferProg_env_87)

/- HOL4: nsoptbind_v =
  Closure (merge_env inferProg_env_88 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Fun «v2»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nsbind»)); Var (Short «v1»)];
                     Var (Short «v4»)]; Var (Short «v2»)])]))) -/
def nsoptbind_v : v :=
  Closure (merge_env inferProg_env_88 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v2"))
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_cakeProg"))
                              («namespace».Short (implode (lit "namespace_nsbind")))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v4")))],
                  Ident («namespace».Short (implode (lit "v2")))])])))

/- HOL4: inferProg_env_89 = write «nsoptbind» nsoptbind_v inferProg_env_88 -/
def inferProg_env_89 : sem_env v := write (implode (lit "nsoptbind")) nsoptbind_v inferProg_env_88

/- HOL4: check_dups_v =
  Recclosure (merge_env inferProg_env_89 (merge_env parserProg_env_132 init_env))
    [(«check_dups»,«v6»,
      Fun «v5»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],
                Fun «v1» (Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v1»)]));
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                If (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v4»)]; Var (Short «v3»)])
                  (Fun «v2»
                     (Con NONE
                        [Con (SOME (Short «M_failure»))
                           [Con NONE
                              [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v6»)];
                               App Opapp [Var (Short «v5»); Var (Short «v4»)]]]; Var (Short «v2»)]))
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «check_dups»); Var (Short «v6»)]; Var (Short «v5»)];
                      Var (Short «v3»)]))])))] «check_dups» -/
def check_dups_v : v :=
  Recclosure (merge_env inferProg_env_89 (merge_env parserProg_env_132 init_env))
    [(implode (lit "check_dups"), implode (lit "v6"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Fun (implode (lit "v1"))
                    (Con none
                      [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                        Ident («namespace».Short (implode (lit "v1")))])),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  If
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v3")))])
                    (Fun (implode (lit "v2"))
                      (Con none
                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                            [Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v4")))]]],
                          Ident («namespace».Short (implode (lit "v2")))]))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "check_dups"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v3")))]))])))]
    (implode (lit "check_dups"))

/- HOL4: inferProg_env_90 = write «check_dups» check_dups_v inferProg_env_89 -/
def inferProg_env_90 : sem_env v := write (implode (lit "check_dups")) check_dups_v inferProg_env_89

/- HOL4: open_ienv_v =
  Closure (merge_env inferProg_env_90 (merge_env parserProg_env_132 init_env)) «v5»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nsopen»)); Var (Short «v5»)];
              App Opapp [Var (Short «recordtypeinf_envseldefinf_v»); Var (Short «v4»)]])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat
              (App Opapp
                 [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nsopen»)); Var (Short «v5»)];
                  App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v4»)]])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                Mat
                  (App Opapp
                     [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nsopen»)); Var (Short «v5»)];
                      App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v4»)]])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                    Con (SOME (Short «Some»))
                      [Con (SOME (Short «Recordtypeinf_env»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])])])])) -/
def open_ienv_v : v :=
  Closure (merge_env inferProg_env_90 (merge_env parserProg_env_132 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_cakeProg"))
                    («namespace».Short (implode (lit "namespace_nsopen")))),
                Ident («namespace».Short (implode (lit "v5")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v"))),
                Ident («namespace».Short (implode (lit "v4")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_cakeProg"))
                          («namespace».Short (implode (lit "namespace_nsopen")))),
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                      Ident («namespace».Short (implode (lit "v4")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_cakeProg"))
                                («namespace».Short (implode (lit "namespace_nsopen")))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                            Ident («namespace».Short (implode (lit "v4")))]])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]])])])]))

/- HOL4: inferProg_env_91 = write «open_ienv» open_ienv_v inferProg_env_90 -/
def inferProg_env_91 : sem_env v := write (implode (lit "open_ienv")) open_ienv_v inferProg_env_90

/- HOL4: mod_path_to_string_v =
  Recclosure (merge_env inferProg_env_91 (merge_env parserProg_env_132 init_env))
    [(«mod_path_to_string»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (StrLit «»));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)]) (Var (Short «v2»))
            (App Strcat
               [Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   Con (SOME (Short «::»))
                     [Lit (StrLit «.»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «mod_path_to_string»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]))])]
    «mod_path_to_string» -/
def mod_path_to_string_v : v :=
  Recclosure (merge_env inferProg_env_91 (merge_env parserProg_env_132 init_env))
    [(implode (lit "mod_path_to_string"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (StrLit (implode []))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              If
                (App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v1")))])
                (Ident («namespace».Short (implode (lit "v2"))))
                (App Strcat
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "."))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "mod_path_to_string"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]))])]
    (implode (lit "mod_path_to_string"))

/- HOL4: inferProg_env_92 = write «mod_path_to_string» mod_path_to_string_v inferProg_env_91 -/
def inferProg_env_92 : sem_env v :=
  write (implode (lit "mod_path_to_string")) mod_path_to_string_v inferProg_env_91

/- HOL4: infer_open_v =
  Closure (merge_env inferProg_env_92 (merge_env parserProg_env_132 init_env)) «v5»
    (Fun «v6»
       (Fun «v4»
          (Mat (App Opapp [App Opapp [Var (Short «open_ienv»); Var (Short «v6»)]; Var (Short «v4»)])
             [(Pcon (SOME (Short «None»)) [],
               Fun «v1»
                 (Con NONE
                    [Con (SOME (Short «M_failure»))
                       [Con NONE
                          [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v5»)];
                           App Strcat
                             [Con (SOME (Short «::»))
                                [Lit (StrLit «Undefined module: »);
                                 Con (SOME (Short «::»))
                                   [App Opapp [Var (Short «mod_path_to_string»); Var (Short «v6»)];
                                    Con (SOME (Short «[]»)) []]]]]]; Var (Short «v1»)]));
              (Pcon (SOME (Short «Some»)) [Pvar «v3»],
               Fun «v2» (Con NONE [Con (SOME (Short «M_success»)) [Var (Short «v3»)]; Var (Short «v2»)]))]))) -/
def infer_open_v : v :=
  Closure (merge_env inferProg_env_92 (merge_env parserProg_env_132 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Mat
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "open_ienv"))), Ident («namespace».Short (implode (lit "v6")))],
              Ident («namespace».Short (implode (lit "v4")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Fun (implode (lit "v1"))
                (Con none
                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                      [Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            App Strcat
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "Undefined module: "))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "mod_path_to_string"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    Ident («namespace».Short (implode (lit "v1")))])),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
              Fun (implode (lit "v2"))
                (Con none
                  [Con (some («namespace».Short (implode (lit "M_success"))))
                      [Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]))])))

/- HOL4: inferProg_env_93 = write «infer_open» infer_open_v inferProg_env_92 -/
def inferProg_env_93 : sem_env v := write (implode (lit "infer_open")) infer_open_v inferProg_env_92

/- HOL4: extend_dec_ienv_v =
  Closure (merge_env inferProg_env_93 (merge_env parserProg_env_132 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «Recordtypeinf_env»))
          [App Opapp
             [App Opapp
                [Var (Long «from_cakeProg» (Short «namespace_nsappend»));
                 App Opapp [Var (Short «recordtypeinf_envseldefinf_v»); Var (Short «v2»)]];
              App Opapp [Var (Short «recordtypeinf_envseldefinf_v»); Var (Short «v1»)]];
           App Opapp
             [App Opapp
                [Var (Long «from_cakeProg» (Short «namespace_nsappend»));
                 App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v2»)]];
              App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v1»)]];
           App Opapp
             [App Opapp
                [Var (Long «from_cakeProg» (Short «namespace_nsappend»));
                 App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v2»)]];
              App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v1»)]]])) -/
def extend_dec_ienv_v : v :=
  Closure (merge_env inferProg_env_93 (merge_env parserProg_env_132 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
        [App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_cakeProg"))
                      («namespace».Short (implode (lit "namespace_nsappend")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v"))),
                      Ident («namespace».Short (implode (lit "v2")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_cakeProg"))
                      («namespace».Short (implode (lit "namespace_nsappend")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                      Ident («namespace».Short (implode (lit "v2")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_cakeProg"))
                      («namespace».Short (implode (lit "namespace_nsappend")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                      Ident («namespace».Short (implode (lit "v2")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t"))),
                  Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: inferProg_env_94 = write «extend_dec_ienv» extend_dec_ienv_v inferProg_env_93 -/
def inferProg_env_94 : sem_env v := write (implode (lit "extend_dec_ienv")) extend_dec_ienv_v inferProg_env_93

/- HOL4: <pretty text omitted: 148779 term nodes> -/
def infer_e_v : v :=
  Recclosure (merge_env inferProg_env_94 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_e"), implode (lit "v219"),
        Fun (implode (lit "v218"))
          (Fun (implode (lit "v220"))
            (Fun (implode (lit "v221"))
              (Mat (Ident («namespace».Short (implode (lit "v220"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                      [Pvar (implode (lit "v13"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v9"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              Ident («namespace».Short (implode (lit "v9")))],
                                          Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                                              Ident («namespace».Short (implode (lit "texn_num")))]],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v5"))],
                                            Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                                                  Ident («namespace».Short (implode (lit "v7")))])
                                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v1"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_success"))))
                                                              [Ident («namespace».Short (implode (lit "v1")))],
                                                            Ident («namespace».Short (implode (lit "v3")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v2"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v2")))],
                                                            Ident («namespace».Short (implode (lit "v3")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v6"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v6")))],
                                                Ident («namespace».Short (implode (lit "v7")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v10"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v11")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                      [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v22"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                            [Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Lit (StrLit (implode (lit "No patterns in handle")))]],
                          Ident («namespace».Short (implode (lit "v221")))])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "infer_e"))),
                                        Ident («namespace».Short (implode (lit "v219")))],
                                    Ident («namespace».Short (implode (lit "v218")))],
                                Ident («namespace».Short (implode (lit "v23")))],
                            Ident («namespace».Short (implode (lit "v221")))])
                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Mat (Ident («namespace».Short (implode (lit "v21"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                    [Pvar (implode (lit "v18"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "infer_pes"))),
                                                            Ident («namespace».Short (implode (lit "v219")))],
                                                        Ident («namespace».Short (implode (lit "v218")))],
                                                    Ident («namespace».Short (implode (lit "v22")))],
                                                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                    Ident («namespace».Short (implode (lit "texn_num")))]],
                                            Ident («namespace».Short (implode (lit "v18")))],
                                        Ident («namespace».Short (implode (lit "v20")))])
                                    [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                [Pvar (implode (lit "v14"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "M_success"))))
                                                    [Ident («namespace».Short (implode (lit "v18")))],
                                                  Ident («namespace».Short (implode (lit "v16")))]),
                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                [Pvar (implode (lit "v15"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v16")))])])]),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v19"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Ident («namespace».Short (implode (lit "v19")))],
                                      Ident («namespace».Short (implode (lit "v20")))])])])),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Pvar (implode (lit "v30"))],
                    Mat (Ident («namespace».Short (implode (lit "v30"))))
                      [(Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                            [Pvar (implode (lit "v24"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tint_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                            [Pvar (implode (lit "v25"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tchar_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                            [Pvar (implode (lit "v26"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tstring_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                            [Pvar (implode (lit "v27"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tword8_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                            [Pvar (implode (lit "v28"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tword64_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                            [Pvar (implode (lit "v29"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "tdouble_num")))]],
                              Ident («namespace».Short (implode (lit "v221")))])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                      [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                    Mat (Ident («namespace».Short (implode (lit "v57"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "infer_es"))),
                                            Ident («namespace».Short (implode (lit "v219")))],
                                        Ident («namespace».Short (implode (lit "v218")))],
                                    Ident («namespace».Short (implode (lit "v56")))],
                                Ident («namespace».Short (implode (lit "v221")))])
                            [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                Mat (Ident («namespace».Short (implode (lit "v34"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v31"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_success"))))
                                            [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                [Ident («namespace».Short (implode (lit "v31"))),
                                                  Ident («namespace».Short (implode (lit "ttup_num")))]],
                                          Ident («namespace».Short (implode (lit "v33")))]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v32"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v32")))],
                                          Ident («namespace».Short (implode (lit "v33")))])])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v55"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                                Ident («namespace».Short (implode (lit "v219")))],
                                            Lit (StrLit (implode (lit "constructor")))],
                                        Ident («namespace».Short (implode (lit "v55")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                                        Ident («namespace».Short (implode (lit "v218")))]],
                                Ident («namespace».Short (implode (lit "v221")))])
                            [(Pcon none [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                Mat (Ident («namespace».Short (implode (lit "v54"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v51"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "infer_es"))),
                                                        Ident («namespace».Short (implode (lit "v219")))],
                                                    Ident («namespace».Short (implode (lit "v218")))],
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            Ident («namespace».Short (implode (lit "v53")))])
                                        [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                            Mat (Ident («namespace».Short (implode (lit "v50"))))
                                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                    [Pvar (implode (lit "v47"))],
                                                  Mat
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                                    Ident («namespace».Short (implode (lit "v51")))]]],
                                                        Ident («namespace».Short (implode (lit "v49")))])
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v46"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                                [Pvar (implode (lit "v43"))],
                                                              Mat
                                                                (If
                                                                  (App (Test ast.Equal IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v47")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "fst"))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "snd"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v51")))]]]])
                                                                  (Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_success"))))
                                                                        [Con none []],
                                                                      Ident («namespace».Short (implode (lit "v45")))])
                                                                  (Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_failure"))))
                                                                        [Con none
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "recordtypeloc_err_infoseldefloc"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v219")))],
                                                                              App Strcat
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode
                                                                                            (lit "Constructor "))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "id_to_string"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v55")))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (StrLit
                                                                                                  (implode
                                                                                                    (lit " given "))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit "Int"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "toString")))),
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "List"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "length")))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v47")))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (StrLit
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              " arguments, but expected "))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Long
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Int"))
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "toString")))),
                                                                                                              App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Long
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "List"))
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "length")))),
                                                                                                                  App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "fst"))),
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "snd"))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v51")))]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]],
                                                                      Ident («namespace».Short (implode (lit "v45")))]))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v42")),
                                                                        Pvar (implode (lit "v41"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v42"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Pvar (implode (lit "v39"))],
                                                                          Mat
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "add_constraints"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v219")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v47")))],
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode (lit "List"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "map")))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "infer_type_subst"))),
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "List"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "zip")))),
                                                                                                    Con none
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "fst"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v51")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v43")))]]]],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "fst"))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "snd"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v51")))]]]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v41")))])
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v38")),
                                                                                    Pvar (implode (lit "v37"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v38"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_success"))))
                                                                                        [Pvar (implode (lit "v35"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Infer_tapp"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v43"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "snd"))),
                                                                                                      App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "snd"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v51")))]]]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v37")))]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_failure"))))
                                                                                        [Pvar (implode (lit "v36"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v36")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v37")))])])]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_failure"))))
                                                                            [Pvar (implode (lit "v40"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v40")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v41")))])])]),
                                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                                [Pvar (implode (lit "v44"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Ident («namespace».Short (implode (lit "v44")))],
                                                                  Ident («namespace».Short (implode (lit "v45")))])])]),
                                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Pvar (implode (lit "v48"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Ident («namespace».Short (implode (lit "v48")))],
                                                      Ident («namespace».Short (implode (lit "v49")))])])]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v52"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v52")))],
                                          Ident («namespace».Short (implode (lit "v53")))])])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Pvar (implode (lit "v66"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                          Ident («namespace».Short (implode (lit "v219")))],
                                      Lit (StrLit (implode (lit "variable")))],
                                  Ident («namespace».Short (implode (lit "v66")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v"))),
                                  Ident («namespace».Short (implode (lit "v218")))]],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                          Mat (Ident («namespace».Short (implode (lit "v65"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v62"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "fst"))),
                                              Ident («namespace».Short (implode (lit "v62")))]],
                                      Ident («namespace».Short (implode (lit "v64")))])
                                  [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                      Mat (Ident («namespace».Short (implode (lit "v61"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v58"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "infer_debruijn_subst"))),
                                                            Ident («namespace».Short (implode (lit "v58")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "snd"))),
                                                            Ident («namespace».Short (implode (lit "v62")))]]],
                                                Ident («namespace».Short (implode (lit "v60")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v59"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v59")))],
                                                Ident («namespace».Short (implode (lit "v60")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v63"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v63")))],
                                    Ident («namespace».Short (implode (lit "v64")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                      [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                          Mat (Ident («namespace».Short (implode (lit "v74"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v71"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "infer_e"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "recordtypeinf_envseldefinf_v_fupd"))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long
                                                                          (implode (lit "from_cakeProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "namespace_nsbind")))),
                                                                      Ident («namespace».Short (implode (lit "v76")))],
                                                                  Con none
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Ident («namespace».Short (implode (lit "v71")))]],
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "recordtypeinf_envseldefinf_v"))),
                                                                  Ident («namespace».Short (implode (lit "v218")))]]]],
                                                  Ident («namespace».Short (implode (lit "v218")))]],
                                          Ident («namespace».Short (implode (lit "v75")))],
                                      Ident («namespace».Short (implode (lit "v73")))])
                                  [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                      Mat (Ident («namespace».Short (implode (lit "v70"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v67"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v71"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v67"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Ident («namespace».Short (implode (lit "tfn_num")))]],
                                                Ident («namespace».Short (implode (lit "v69")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v68"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v68")))],
                                                Ident («namespace».Short (implode (lit "v69")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v72"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v73")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_es"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v85")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                          Mat (Ident («namespace».Short (implode (lit "v84"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v81"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "constrain_op"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              Ident («namespace».Short (implode (lit "v86")))],
                                          Ident («namespace».Short (implode (lit "v81")))],
                                      Ident («namespace».Short (implode (lit "v83")))])
                                  [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Mat (Ident («namespace».Short (implode (lit "v80"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v77"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [Ident («namespace».Short (implode (lit "v77")))],
                                                Ident («namespace».Short (implode (lit "v79")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v78"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v82"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v82")))],
                                    Ident («namespace».Short (implode (lit "v83")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                      [Pvar (implode (lit "v105")), Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v104")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                          Mat (Ident («namespace».Short (implode (lit "v102"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v99"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "infer_e"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              Ident («namespace».Short (implode (lit "v218")))],
                                          Ident («namespace».Short (implode (lit "v103")))],
                                      Ident («namespace».Short (implode (lit "v101")))])
                                  [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                                      Mat (Ident («namespace».Short (implode (lit "v98"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v95"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                              Ident («namespace».Short (implode (lit "v219")))],
                                                          Ident («namespace».Short (implode (lit "v99")))],
                                                      Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                          Ident («namespace».Short (implode (lit "tbool_num")))]],
                                                  Ident («namespace».Short (implode (lit "v97")))])
                                              [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v94"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v91"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "add_constraint"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v219")))],
                                                                      Ident («namespace».Short (implode (lit "v95")))],
                                                                  Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "Infer_tapp"))))
                                                                    [Con (some («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "tbool_num")))]],
                                                              Ident («namespace».Short (implode (lit "v93")))])
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v90")),
                                                                  Pvar (implode (lit "v89"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v90"))))
                                                                [(Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_success"))))
                                                                      [Pvar (implode (lit "v87"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_success"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Infer_tapp"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  [],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "tbool_num")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v89")))]),
                                                                  (Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_failure"))))
                                                                      [Pvar (implode (lit "v88"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v88")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v89")))])])]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v92"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v92")))],
                                                            Ident («namespace».Short (implode (lit "v93")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v96"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v96")))],
                                                Ident («namespace».Short (implode (lit "v97")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v100"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v100")))],
                                    Ident («namespace».Short (implode (lit "v101")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                      [Pvar (implode (lit "v128")), Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v128")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                          Mat (Ident («namespace».Short (implode (lit "v125"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v122"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              Ident («namespace».Short (implode (lit "v122")))],
                                          Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                                              Ident («namespace».Short (implode (lit "tbool_num")))]],
                                      Ident («namespace».Short (implode (lit "v124")))])
                                  [(Pcon none [Pvar (implode (lit "v121")), Pvar (implode (lit "v120"))],
                                      Mat (Ident («namespace».Short (implode (lit "v121"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v118"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "infer_e"))),
                                                              Ident («namespace».Short (implode (lit "v219")))],
                                                          Ident («namespace».Short (implode (lit "v218")))],
                                                      Ident («namespace».Short (implode (lit "v127")))],
                                                  Ident («namespace».Short (implode (lit "v120")))])
                                              [(Pcon none [Pvar (implode (lit "v117")), Pvar (implode (lit "v116"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v117"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v114"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "infer_e"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v219")))],
                                                                      Ident («namespace».Short (implode (lit "v218")))],
                                                                  Ident («namespace».Short (implode (lit "v126")))],
                                                              Ident («namespace».Short (implode (lit "v116")))])
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v113")),
                                                                  Pvar (implode (lit "v112"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v113"))))
                                                                [(Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_success"))))
                                                                      [Pvar (implode (lit "v110"))],
                                                                    Mat
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "add_constraint"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v219")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v114")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v110")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v112")))])
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v109")),
                                                                              Pvar (implode (lit "v108"))],
                                                                          Mat
                                                                            (Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v109"))))
                                                                            [(Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "M_success"))))
                                                                                  [Pvar (implode (lit "v106"))],
                                                                                Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "M_success"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v114")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v108")))]),
                                                                              (Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "M_failure"))))
                                                                                  [Pvar (implode (lit "v107"))],
                                                                                Con none
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "M_failure"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v107")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v108")))])])]),
                                                                  (Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_failure"))))
                                                                      [Pvar (implode (lit "v111"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v111")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v112")))])])]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v115"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v115")))],
                                                            Ident («namespace».Short (implode (lit "v116")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v119"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v119")))],
                                                Ident («namespace».Short (implode (lit "v120")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v123"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v123")))],
                                    Ident («namespace».Short (implode (lit "v124")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                      [Pvar (implode (lit "v142")), Pvar (implode (lit "v141"))],
                    If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v141"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                            [Con none
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Lit (StrLit (implode (lit "No patterns in case")))]],
                          Ident («namespace».Short (implode (lit "v221")))])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "infer_e"))),
                                        Ident («namespace».Short (implode (lit "v219")))],
                                    Ident («namespace».Short (implode (lit "v218")))],
                                Ident («namespace».Short (implode (lit "v142")))],
                            Ident («namespace».Short (implode (lit "v221")))])
                        [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                            Mat (Ident («namespace».Short (implode (lit "v140"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                    [Pvar (implode (lit "v137"))],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                                        Ident («namespace».Short (implode (lit "v139")))])
                                    [(Pcon none [Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                                        Mat (Ident («namespace».Short (implode (lit "v136"))))
                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                [Pvar (implode (lit "v133"))],
                                              Mat
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "infer_pes"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v219")))],
                                                                    Ident («namespace».Short (implode (lit "v218")))],
                                                                Ident («namespace».Short (implode (lit "v141")))],
                                                            Ident («namespace».Short (implode (lit "v137")))],
                                                        Ident («namespace».Short (implode (lit "v133")))],
                                                    Ident («namespace».Short (implode (lit "v135")))])
                                                [(Pcon none [Pvar (implode (lit "v132")), Pvar (implode (lit "v131"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v132"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                            [Pvar (implode (lit "v129"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                                                [Ident («namespace».Short (implode (lit "v133")))],
                                                              Ident («namespace».Short (implode (lit "v131")))]),
                                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                            [Pvar (implode (lit "v130"))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                                [Ident («namespace».Short (implode (lit "v130")))],
                                                              Ident («namespace».Short (implode (lit "v131")))])])]),
                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                [Pvar (implode (lit "v134"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Ident («namespace».Short (implode (lit "v134")))],
                                                  Ident («namespace».Short (implode (lit "v135")))])])]),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v138"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Ident («namespace».Short (implode (lit "v138")))],
                                      Ident («namespace».Short (implode (lit "v139")))])])])),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                      [Pvar (implode (lit "v153")), Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v152")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v150")), Pvar (implode (lit "v149"))],
                          Mat (Ident («namespace».Short (implode (lit "v150"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v147"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "infer_e"))),
                                                  Ident («namespace».Short (implode (lit "v219")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "recordtypeinf_envseldefinf_v_fupd"))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "nsoptbind"))),
                                                                      Ident («namespace».Short (implode (lit "v153")))],
                                                                  Con none
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v147")))]],
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "recordtypeinf_envseldefinf_v"))),
                                                                  Ident («namespace».Short (implode (lit "v218")))]]]],
                                                  Ident («namespace».Short (implode (lit "v218")))]],
                                          Ident («namespace».Short (implode (lit "v151")))],
                                      Ident («namespace».Short (implode (lit "v149")))])
                                  [(Pcon none [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                                      Mat (Ident («namespace».Short (implode (lit "v146"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v143"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [Ident («namespace».Short (implode (lit "v143")))],
                                                Ident («namespace».Short (implode (lit "v145")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v144"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v144")))],
                                                Ident («namespace».Short (implode (lit "v145")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v148"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v148")))],
                                    Ident («namespace».Short (implode (lit "v149")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                      [Pvar (implode (lit "v184")), Pvar (implode (lit "v183"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "check_dups"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Fun (implode (lit "v154"))
                                    (App Strcat
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit "Duplicate function name "))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v154"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit
                                                      (StrLit
                                                        (implode (lit " in mutually recursive function definition"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "fst")))],
                                  Ident («namespace».Short (implode (lit "v184")))]],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v182")), Pvar (implode (lit "v181"))],
                          Mat (Ident («namespace».Short (implode (lit "v182"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v179"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v184")))]],
                                      Ident («namespace».Short (implode (lit "v181")))])
                                  [(Pcon none [Pvar (implode (lit "v178")), Pvar (implode (lit "v177"))],
                                      Mat (Ident («namespace».Short (implode (lit "v178"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v175"))],
                                            Mat
                                              (Con (some («namespace».Short (implode (lit "M_success"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_cakeProg"))
                                                              («namespace».Short (implode (lit "namespace_nsappend")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_cakeProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_alist_to_ns")))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_bvlProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "list_map2_2")))),
                                                                          Fun (implode (lit "v160"))
                                                                            (Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v160"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v159")),
                                                                                      Pvar (implode (lit "v158"))],
                                                                                  Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v158"))))
                                                                                    [(Pcon none
                                                                                          [Pvar (implode (lit "v157")),
                                                                                            Pvar
                                                                                              (implode (lit "v156"))],
                                                                                        Fun (implode (lit "v155"))
                                                                                          (Con none
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v159"))),
                                                                                              Con none
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v155")))]]))])])],
                                                                      Ident («namespace».Short (implode (lit "v184")))],
                                                                  Ident («namespace».Short (implode (lit "v175")))]]],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "recordtypeinf_envseldefinf_v"))),
                                                          Ident («namespace».Short (implode (lit "v218")))]]])
                                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                    [Pvar (implode (lit "v173"))],
                                                  Mat
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "infer_funs"))),
                                                                    Ident («namespace».Short (implode (lit "v219")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "recordtypeinf_envseldefinf_v_fupd"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "const"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v173")))]],
                                                                    Ident («namespace».Short (implode (lit "v218")))]],
                                                            Ident («namespace».Short (implode (lit "v184")))],
                                                        Ident («namespace».Short (implode (lit "v177")))])
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v172")), Pvar (implode (lit "v171"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v172"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                                [Pvar (implode (lit "v169"))],
                                                              Mat
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "add_constraints"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v219")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v175")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v169")))],
                                                                    Ident («namespace».Short (implode (lit "v171")))])
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v168")),
                                                                        Pvar (implode (lit "v167"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v168"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Pvar (implode (lit "v165"))],
                                                                          Mat
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "infer_e"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v219")))],
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "recordtypeinf_envseldefinf_v_fupd"))),
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "const"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v173")))]],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v218")))]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v183")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v167")))])
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v164")),
                                                                                    Pvar (implode (lit "v163"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v164"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_success"))))
                                                                                        [Pvar (implode (lit "v161"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v161")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v163")))]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_failure"))))
                                                                                        [Pvar (implode (lit "v162"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v162")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v163")))])])]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_failure"))))
                                                                            [Pvar (implode (lit "v166"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v166")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v167")))])])]),
                                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                                [Pvar (implode (lit "v170"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Ident («namespace».Short (implode (lit "v170")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v171")))])])]),
                                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Pvar (implode (lit "v174"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Ident («namespace».Short (implode (lit "v174")))],
                                                      Ident («namespace».Short (implode (lit "v177")))])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v176"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v176")))],
                                                Ident («namespace».Short (implode (lit "v177")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v180"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v180")))],
                                    Ident («namespace».Short (implode (lit "v181")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                      [Pvar (implode (lit "v199")), Pvar (implode (lit "v198"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v199")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v197")), Pvar (implode (lit "v196"))],
                          Mat (Ident («namespace».Short (implode (lit "v197"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v194"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "type_name_check_subst"))),
                                                          Ident («namespace».Short (implode (lit "v219")))],
                                                      Fun (implode (lit "v185"))
                                                        (App Strcat
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "Type variable "))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v185"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit
                                                                          (StrLit
                                                                            (implode
                                                                              (lit " found in type annotation. "))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode
                                                                                  (lit
                                                                                    "Type variables are not supported in type annotations."))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]])],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                      Ident («namespace».Short (implode (lit "v218")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v198")))],
                                      Ident («namespace».Short (implode (lit "v196")))])
                                  [(Pcon none [Pvar (implode (lit "v193")), Pvar (implode (lit "v192"))],
                                      Mat (Ident («namespace».Short (implode (lit "v193"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v190"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                              Ident («namespace».Short (implode (lit "v219")))],
                                                          Ident («namespace».Short (implode (lit "v194")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "infer_type_subst"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Ident («namespace».Short (implode (lit "v190")))]],
                                                  Ident («namespace».Short (implode (lit "v192")))])
                                              [(Pcon none [Pvar (implode (lit "v189")), Pvar (implode (lit "v188"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v189"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v186"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_success"))))
                                                              [Ident («namespace».Short (implode (lit "v194")))],
                                                            Ident («namespace».Short (implode (lit "v188")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v187"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v187")))],
                                                            Ident («namespace».Short (implode (lit "v188")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v191"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v191")))],
                                                Ident («namespace».Short (implode (lit "v192")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v195"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v195")))],
                                    Ident («namespace».Short (implode (lit "v196")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                      [Pvar (implode (lit "v201")), Pvar (implode (lit "v200"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "infer_e"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "recordtypeloc_err_infoseldefloc_fupd"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v200")))]]],
                                        Ident («namespace».Short (implode (lit "v219")))]],
                                Ident («namespace».Short (implode (lit "v218")))],
                            Ident («namespace».Short (implode (lit "v201")))],
                        Ident («namespace».Short (implode (lit "v221")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                      [Pvar (implode (lit "v207")), Pvar (implode (lit "v206"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_open"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v207")))],
                              Ident («namespace».Short (implode (lit "v218")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v205")), Pvar (implode (lit "v204"))],
                          Mat (Ident («namespace».Short (implode (lit "v205"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v202"))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "infer_e"))),
                                                Ident («namespace».Short (implode (lit "v219")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "extend_dec_ienv"))),
                                                    Ident («namespace».Short (implode (lit "v202")))],
                                                Ident («namespace».Short (implode (lit "v218")))]],
                                        Ident («namespace».Short (implode (lit "v206")))],
                                    Ident («namespace».Short (implode (lit "v204")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v203"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v203")))],
                                    Ident («namespace».Short (implode (lit "v204")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                      [Pvar (implode (lit "v217")), Pvar (implode (lit "v216"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v219")))],
                                  Ident («namespace».Short (implode (lit "v218")))],
                              Ident («namespace».Short (implode (lit "v217")))],
                          Ident («namespace».Short (implode (lit "v221")))])
                      [(Pcon none [Pvar (implode (lit "v215")), Pvar (implode (lit "v214"))],
                          Mat (Ident («namespace».Short (implode (lit "v215"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v212"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "infer_shape"))),
                                                      Ident («namespace».Short (implode (lit "v219")))],
                                                  Ident («namespace».Short (implode (lit "v218")))],
                                              Ident («namespace».Short (implode (lit "v216")))],
                                          Ident («namespace».Short (implode (lit "v212")))],
                                      Ident («namespace».Short (implode (lit "v214")))])
                                  [(Pcon none [Pvar (implode (lit "v211")), Pvar (implode (lit "v210"))],
                                      Mat (Ident («namespace».Short (implode (lit "v211"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v208"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [Ident («namespace».Short (implode (lit "v212")))],
                                                Ident («namespace».Short (implode (lit "v210")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v209"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v209")))],
                                                Ident («namespace».Short (implode (lit "v210")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                  [Pvar (implode (lit "v213"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v213")))],
                                    Ident («namespace».Short (implode (lit "v214")))])])])])))),
      (implode (lit "infer_es"), implode (lit "v12"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "M_success"))))
                          [Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v14")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_e"))),
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          Ident («namespace».Short (implode (lit "v14")))])
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v5"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "infer_es"))),
                                                  Ident («namespace».Short (implode (lit "v12")))],
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v9")))],
                                      Ident («namespace».Short (implode (lit "v7")))])
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v1"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_success"))))
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v5"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]],
                                                Ident («namespace».Short (implode (lit "v3")))]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v2"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v3")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v6"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v7")))])])])])))),
      (implode (lit "infer_pes"), implode (lit "v34"),
        Fun (implode (lit "v33"))
          (Fun (implode (lit "v35"))
            (Fun (implode (lit "v37"))
              (Fun (implode (lit "v38"))
                (Fun (implode (lit "v36"))
                  (Mat (Ident («namespace».Short (implode (lit "v35"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                            Ident («namespace».Short (implode (lit "v36")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        Mat (Ident («namespace».Short (implode (lit "v32"))))
                          [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "infer_p"))),
                                                Ident («namespace».Short (implode (lit "v34")))],
                                            Ident («namespace».Short (implode (lit "v33")))],
                                        Ident («namespace».Short (implode (lit "v30")))],
                                    Ident («namespace».Short (implode (lit "v36")))])
                                [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                    Mat (Ident («namespace».Short (implode (lit "v28"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v25"))],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "check_dups"))),
                                                            Ident («namespace».Short (implode (lit "v34")))],
                                                        Fun (implode (lit "v1"))
                                                          (App Strcat
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (StrLit (implode (lit "Duplicate variable "))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (StrLit (implode (lit " in pattern"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]])],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "fst")))],
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "snd"))),
                                                            Ident («namespace».Short (implode (lit "v25")))]]],
                                                Ident («namespace».Short (implode (lit "v27")))])
                                            [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                Mat (Ident («namespace».Short (implode (lit "v24"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                        [Pvar (implode (lit "v21"))],
                                                      Mat
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "add_constraint"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v34")))],
                                                                    Ident («namespace».Short (implode (lit "v37")))],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                                    Ident («namespace».Short (implode (lit "v25")))]],
                                                            Ident («namespace».Short (implode (lit "v23")))])
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                              [(Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_success"))))
                                                                    [Pvar (implode (lit "v17"))],
                                                                  Mat
                                                                    (App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "infer_e"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v34")))],
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "recordtypeinf_envseldefinf_v_fupd"))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "const"))),
                                                                                            App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_cakeProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "namespace_nsappend")))),
                                                                                                    App Opapp
                                                                                                      [Ident
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "from_cakeProg"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "namespace_alist_to_ns")))),
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "List"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "map")))),
                                                                                                                Fun
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v4"))
                                                                                                                  (Mat
                                                                                                                    (Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v4"))))
                                                                                                                    [(Pcon
                                                                                                                          none
                                                                                                                          [Pvar
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v3")),
                                                                                                                            Pvar
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v2"))],
                                                                                                                        Con
                                                                                                                          none
                                                                                                                          [Ident
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "v3"))),
                                                                                                                            Con
                                                                                                                              none
                                                                                                                              [Lit
                                                                                                                                  (IntLit
                                                                                                                                    (int_of_num
                                                                                                                                      0)),
                                                                                                                                Ident
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "v2")))]])])],
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "snd"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v25")))]]]],
                                                                                                App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "recordtypeinf_envseldefinf_v"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v33")))]]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v33")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v29")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v19")))])
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v16")),
                                                                            Pvar (implode (lit "v15"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v16"))))
                                                                          [(Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_success"))))
                                                                                [Pvar (implode (lit "v13"))],
                                                                              Mat
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "add_constraint"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v34")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v38")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v15")))])
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v12")),
                                                                                        Pvar (implode (lit "v11"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v12"))))
                                                                                      [(Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Pvar (implode (lit "v9"))],
                                                                                          Mat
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
                                                                                                                            "infer_pes"))),
                                                                                                                    Ident
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "v34")))],
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v33")))],
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v31")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v37")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v38")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v11")))])
                                                                                            [(Pcon none
                                                                                                  [Pvar
                                                                                                      (implode
                                                                                                        (lit "v8")),
                                                                                                    Pvar
                                                                                                      (implode
                                                                                                        (lit "v7"))],
                                                                                                Mat
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v8"))))
                                                                                                  [(Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "M_success"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v5"))],
                                                                                                      Con none
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "M_success"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v5")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))]),
                                                                                                    (Pcon
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "M_failure"))))
                                                                                                        [Pvar
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v6"))],
                                                                                                      Con none
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "M_failure"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v6")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v7")))])])]),
                                                                                        (Pcon
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Pvar
                                                                                                (implode (lit "v10"))],
                                                                                          Con none
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "M_failure"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v10")))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v11")))])])]),
                                                                            (Pcon
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Pvar (implode (lit "v14"))],
                                                                              Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "M_failure"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v14")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))])])]),
                                                                (Pcon
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Pvar (implode (lit "v18"))],
                                                                  Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_failure"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v18")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v19")))])])]),
                                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Pvar (implode (lit "v22"))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                            [Ident («namespace».Short (implode (lit "v22")))],
                                                          Ident («namespace».Short (implode (lit "v23")))])])]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v26"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v26")))],
                                              Ident («namespace».Short (implode (lit "v27")))])])])])])))))),
      (implode (lit "infer_funs"), implode (lit "v21"),
        Fun (implode (lit "v20"))
          (Fun (implode (lit "v19"))
            (Fun (implode (lit "v22"))
              (Mat (Ident («namespace».Short (implode (lit "v19"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "M_success"))))
                          [Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v22")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                      [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                          Mat (Ident («namespace».Short (implode (lit "v15"))))
                            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                                      Ident («namespace».Short (implode (lit "v22")))])
                                  [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                      Mat (Ident («namespace».Short (implode (lit "v12"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v9"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "infer_e"))),
                                                              Ident («namespace».Short (implode (lit "v21")))],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit "recordtypeinf_envseldefinf_v_fupd"))),
                                                                  App Opapp
                                                                    [Ident («namespace».Short (implode (lit "const"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_cakeProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "namespace_nsbind")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v14")))],
                                                                              Con none
                                                                                [Lit (IntLit (int_of_num 0)),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v9")))]],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "recordtypeinf_envseldefinf_v"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v20")))]]]],
                                                              Ident («namespace».Short (implode (lit "v20")))]],
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v11")))])
                                              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v5"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "infer_funs"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v21")))],
                                                                      Ident («namespace».Short (implode (lit "v20")))],
                                                                  Ident («namespace».Short (implode (lit "v17")))],
                                                              Ident («namespace».Short (implode (lit "v7")))])
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                                                [(Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_success"))))
                                                                      [Pvar (implode (lit "v1"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_success"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Infer_tapp"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v9"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v5"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "tfn_num")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v3")))]),
                                                                  (Pcon
                                                                      (some
                                                                        («namespace».Short (implode (lit "M_failure"))))
                                                                      [Pvar (implode (lit "v2"))],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v3")))])])]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v6"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v6")))],
                                                            Ident («namespace».Short (implode (lit "v7")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v10"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v10")))],
                                                Ident («namespace».Short (implode (lit "v11")))])])])])])]))))]
    (implode (lit "infer_e"))

end inferProg
