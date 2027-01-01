import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg2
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

/- HOL4: is_value_v =
  Recclosure (merge_env inferProg_env_83 (merge_env parserProg_env_132 init_env))
    [(«is_value»,«v34»,
      Mat (Var (Short «v34»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v7»; Pvar «v6»],
          App Opapp
            [App Opapp [Var (Long «List» (Short «all»)); Var (Short «id»)];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»)); Fun «v5» (App Opapp [Var (Short «is_value»); Var (Short «v5»)])];
                Var (Short «v6»)]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v8»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v10»; Pvar «v9»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v12»; Pvar «v11»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v20»; Pvar «v19»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v25»; Pvar «v24»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v27»; Pvar «v26»],
          App Opapp [Var (Short «is_value»); Var (Short «v27»)]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v29»; Pvar «v28»],
          App Opapp [Var (Short «is_value»); Var (Short «v29»)]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v31»; Pvar «v30»],
          App Opapp [Var (Short «is_value»); Var (Short «v30»)]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v33»; Pvar «v32»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])] «is_value» -/
def is_value_v : v :=
  Recclosure (merge_env inferProg_env_83 (merge_env parserProg_env_132 init_env))
    [(implode (lit "is_value"), implode (lit "v34"),
        Mat (Ident («namespace».Short (implode (lit "v34"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                      Ident («namespace».Short (implode (lit "id")))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v5"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "is_value"))),
                                Ident («namespace».Short (implode (lit "v5")))])],
                      Ident («namespace».Short (implode (lit "v6")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v8"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "is_value"))),
                  Ident («namespace».Short (implode (lit "v27")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "is_value"))),
                  Ident («namespace».Short (implode (lit "v29")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "is_value"))),
                  Ident («namespace».Short (implode (lit "v30")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])]
    (implode (lit "is_value"))

/- HOL4: inferProg_env_84 = write «is_value» is_value_v inferProg_env_83 -/
def inferProg_env_84 : sem_env v := write (implode (lit "is_value")) is_value_v inferProg_env_83

/- HOL4: type_name_check_subst_v =
  Recclosure (merge_env inferProg_env_84 (merge_env parserProg_env_132 init_env))
    [(«type_name_check_subst»,«v46»,
      Fun «v47»
        (Fun «v48»
           (Fun «v49»
              (Fun «v50»
                 (Mat (Var (Short «v50»))
                    [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v8»],
                      Fun «v7»
                        (Mat
                           (App Opapp
                              [If
                                 (App Opapp
                                    [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v8»)];
                                     Var (Short «v49»)])
                                 (Fun «v1» (Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v1»)]))
                                 (Fun «v2»
                                    (Con NONE
                                       [Con (SOME (Short «M_failure»))
                                          [Con NONE
                                             [App Opapp
                                                [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v46»)];
                                              App Opapp [Var (Short «v47»); Var (Short «v8»)]]]; Var (Short «v2»)]));
                               Var (Short «v7»)])
                           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                             Mat (Var (Short «v6»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                                 Con NONE
                                   [Con (SOME (Short «M_success»)) [Con (SOME (Short «Tvar»)) [Var (Short «v8»)]];
                                    Var (Short «v5»)]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v4»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v4»)]; Var (Short «v5»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v19»; Pvar «v18»],
                      Fun «v17»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v19»)]; Var (Short «v17»)])
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Mat (Var (Short «v16»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v13»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v46»)];
                                                   Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                          Var (Short «v18»)]; Var (Short «v15»)])
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v12»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v9»],
                                         Con NONE
                                           [Con (SOME (Short «M_success»))
                                              [App Opapp
                                                 [App Opapp [Var (Short «tfn»); Var (Short «v13»)]; Var (Short «v9»)]];
                                            Var (Short «v11»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v10»],
                                         Con NONE
                                           [Con (SOME (Short «M_failure»)) [Var (Short «v10»)]; Var (Short «v11»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v14»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v14»)]; Var (Short «v15»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v25»],
                      Fun «v24»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst_list»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v25»)]; Var (Short «v24»)])
                           [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                             Mat (Var (Short «v23»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v20»],
                                 Con NONE
                                   [Con (SOME (Short «M_success»)) [App Opapp [Var (Short «ttup»); Var (Short «v20»)]];
                                    Var (Short «v22»)]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v21»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v21»)]; Var (Short «v22»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v45»; Pvar «v44»],
                      Fun «v43»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst_list»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v45»)]; Var (Short «v43»)])
                           [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                             Mat (Var (Short «v42»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v39»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «lookup_st_ex»); Var (Short «v46»)];
                                                Lit (StrLit «type constructor»)]; Var (Short «v44»)]; Var (Short «v48»)];
                                       Var (Short «v41»)])
                                   [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                     Mat (Var (Short «v38»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v35»],
                                         App Opapp
                                           [Mat (Var (Short «v35»))
                                              [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                                Fun «v32»
                                                  (Mat
                                                     (App Opapp
                                                        [If
                                                           (App (Test Equal IntT)
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v34»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v45»)]])
                                                           (Fun «v26»
                                                              (Con NONE
                                                                 [Con (SOME (Short «M_success»)) [Con NONE []];
                                                                  Var (Short «v26»)]))
                                                           (Fun «v27»
                                                              (Con NONE
                                                                 [Con (SOME (Short «M_failure»))
                                                                    [Con NONE
                                                                       [App Opapp
                                                                          [Var (Short «recordtypeloc_err_infoseldefloc»);
                                                                           Var (Short «v46»)];
                                                                        App Strcat
                                                                          [Con (SOME (Short «::»))
                                                                             [Lit (StrLit «Type constructor »);
                                                                              Con (SOME (Short «::»))
                                                                                [App Opapp
                                                                                   [Var (Short «id_to_string»);
                                                                                    Var (Short «v44»)];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (StrLit « given »);
                                                                                    Con (SOME (Short «::»))
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Long «Int»
                                                                                               (Short «toString»));
                                                                                          App Opapp
                                                                                            [Var
                                                                                               (Long «List»
                                                                                                  (Short «length»));
                                                                                             Var (Short «v45»)]];
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit
                                                                                            (StrLit
                                                                                               « arguments, but expected »);
                                                                                          Con (SOME (Short «::»))
                                                                                            [App Opapp
                                                                                               [Var
                                                                                                  (Long «Int»
                                                                                                     (Short «toString»));
                                                                                                App Opapp
                                                                                                  [Var
                                                                                                     (Long «List»
                                                                                                        (Short «length»));
                                                                                                   Var (Short «v34»)]];
                                                                                             Con (SOME (Short «[]»)) []]]]]]]]]];
                                                                  Var (Short «v27»)])); Var (Short «v32»)])
                                                     [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                                       Mat (Var (Short «v31»))
                                                         [(Pcon (SOME (Short «M_success»)) [Pvar «v28»],
                                                           Con NONE
                                                             [Con (SOME (Short «M_success»))
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «type_subst_1»);
                                                                       App Opapp
                                                                         [Var (Short «alist_to_fmap»);
                                                                          App Opapp
                                                                            [Var (Long «List» (Short «zip»));
                                                                             Con NONE
                                                                               [Var (Short «v34»); Var (Short «v39»)]]]];
                                                                    Var (Short «v33»)]]; Var (Short «v30»)]);
                                                          (Pcon (SOME (Short «M_failure»)) [Pvar «v29»],
                                                           Con NONE
                                                             [Con (SOME (Short «M_failure»)) [Var (Short «v29»)];
                                                              Var (Short «v30»)])])]))]; Var (Short «v37»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v36»],
                                         Con NONE
                                           [Con (SOME (Short «M_failure»)) [Var (Short «v36»)]; Var (Short «v37»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v40»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v40»)]; Var (Short «v41»)])])]))])))));
     («type_name_check_subst_list»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Fun «v17»
                 (Mat (Var (Short «v17»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Fun «v1»
                        (Con NONE [Con (SOME (Short «M_success»)) [Con (SOME (Short «[]»)) []]; Var (Short «v1»)]));
                     (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                      Fun «v10»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v13»)];
                                           Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)];
                                  Var (Short «v12»)]; Var (Short «v10»)])
                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                             Mat (Var (Short «v9»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v6»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «type_name_check_subst_list»); Var (Short «v13»)];
                                                   Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)];
                                          Var (Short «v11»)]; Var (Short «v8»)])
                                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                     Mat (Var (Short «v5»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v2»],
                                         Con NONE
                                           [Con (SOME (Short «M_success»))
                                              [Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v2»)]];
                                            Var (Short «v4»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v3»],
                                         Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v3»)]; Var (Short «v4»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v7»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v7»)]; Var (Short «v8»)])])]))])))))]
    «type_name_check_subst» -/
def type_name_check_subst_v : v :=
  Recclosure (merge_env inferProg_env_84 (merge_env parserProg_env_132 init_env))
    [(implode (lit "type_name_check_subst"), implode (lit "v46"),
        Fun (implode (lit "v47"))
          (Fun (implode (lit "v48"))
            (Fun (implode (lit "v49"))
              (Fun (implode (lit "v50"))
                (Mat (Ident («namespace».Short (implode (lit "v50"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                        [Pvar (implode (lit "v8"))],
                      Fun (implode (lit "v7"))
                        (Mat
                          (App Opapp
                            [If
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "member")))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v49")))])
                                (Fun (implode (lit "v1"))
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                                      Ident («namespace».Short (implode (lit "v1")))]))
                                (Fun (implode (lit "v2"))
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Con none
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "v47"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Ident («namespace».Short (implode (lit "v2")))])),
                              Ident («namespace».Short (implode (lit "v7")))])
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v6"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v3"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_success"))))
                                          [Con (some («namespace».Short (implode (lit "Tvar"))))
                                              [Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v5")))]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v4"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v5")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Fun (implode (lit "v17"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v17")))])
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              Mat (Ident («namespace».Short (implode (lit "v16"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v13"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "type_name_check_subst"))),
                                                              Ident («namespace».Short (implode (lit "v46")))],
                                                          Ident («namespace».Short (implode (lit "v47")))],
                                                      Ident («namespace».Short (implode (lit "v48")))],
                                                  Ident («namespace».Short (implode (lit "v49")))],
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v15")))])
                                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v9"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "tfn"))),
                                                                Ident («namespace».Short (implode (lit "v13")))],
                                                            Ident («namespace».Short (implode (lit "v9")))]],
                                                    Ident («namespace».Short (implode (lit "v11")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v10"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v10")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v14"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v15")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                        [Pvar (implode (lit "v25"))],
                      Fun (implode (lit "v24"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst_list"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v24")))])
                          [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                              Mat (Ident («namespace».Short (implode (lit "v23"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_success"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ttup"))),
                                                Ident («namespace».Short (implode (lit "v20")))]],
                                        Ident («namespace».Short (implode (lit "v22")))]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v21"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v22")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                      Fun (implode (lit "v43"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst_list"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v43")))])
                          [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                              Mat (Ident («namespace».Short (implode (lit "v42"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v39"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                                          Ident («namespace».Short (implode (lit "v46")))],
                                                      Lit (StrLit (implode (lit "type constructor")))],
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v48")))],
                                          Ident («namespace».Short (implode (lit "v41")))])
                                      [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                          Mat (Ident («namespace».Short (implode (lit "v38"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v35"))],
                                                App Opapp
                                                  [Mat (Ident («namespace».Short (implode (lit "v35"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                          Fun (implode (lit "v32"))
                                                            (Mat
                                                              (App Opapp
                                                                [If
                                                                    (App (Test ast.Equal IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v34")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v45")))]])
                                                                    (Fun (implode (lit "v26"))
                                                                      (Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Con none []],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v26")))]))
                                                                    (Fun (implode (lit "v27"))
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
                                                                                          (implode (lit "v46")))],
                                                                                  App Strcat
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit
                                                                                                  "Type constructor "))),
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
                                                                                                        (lit "v44")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          " given "))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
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
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v45")))]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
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
                                                                                                                  App
                                                                                                                    Opapp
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
                                                                                                                              "v34")))]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]]],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v27")))])),
                                                                  Ident («namespace».Short (implode (lit "v32")))])
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v31")),
                                                                      Pvar (implode (lit "v30"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_success"))))
                                                                          [Pvar (implode (lit "v28"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "M_success"))))
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "type_subst_1"))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "alist_to_fmap"))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "zip")))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v34"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v39")))]]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v33")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v30")))]),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Pvar (implode (lit "v29"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "M_failure"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v29")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v30")))])])]))],
                                                    Ident («namespace».Short (implode (lit "v37")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v36"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v36")))],
                                                    Ident («namespace».Short (implode (lit "v37")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v40"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v40")))],
                                        Ident («namespace».Short (implode (lit "v41")))])])]))]))))),
      (implode (lit "type_name_check_subst_list"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Fun (implode (lit "v17"))
                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Fun (implode (lit "v1"))
                        (Con none
                          [Con (some («namespace».Short (implode (lit "M_success"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Ident («namespace».Short (implode (lit "v1")))])),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Fun (implode (lit "v10"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Ident («namespace».Short (implode (lit "v14")))],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Ident («namespace».Short (implode (lit "v10")))])
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v6"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "type_name_check_subst_list"))),
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v16")))],
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v8")))])
                                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v2"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Ident («namespace».Short (implode (lit "v2")))]],
                                                    Ident («namespace».Short (implode (lit "v4")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Ident («namespace».Short (implode (lit "v4")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v7"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))])])]))])))))]
    (implode (lit "type_name_check_subst"))

/- HOL4: type_name_check_subst_list_v =
  Recclosure (merge_env inferProg_env_84 (merge_env parserProg_env_132 init_env))
    [(«type_name_check_subst»,«v46»,
      Fun «v47»
        (Fun «v48»
           (Fun «v49»
              (Fun «v50»
                 (Mat (Var (Short «v50»))
                    [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v8»],
                      Fun «v7»
                        (Mat
                           (App Opapp
                              [If
                                 (App Opapp
                                    [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v8»)];
                                     Var (Short «v49»)])
                                 (Fun «v1» (Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v1»)]))
                                 (Fun «v2»
                                    (Con NONE
                                       [Con (SOME (Short «M_failure»))
                                          [Con NONE
                                             [App Opapp
                                                [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v46»)];
                                              App Opapp [Var (Short «v47»); Var (Short «v8»)]]]; Var (Short «v2»)]));
                               Var (Short «v7»)])
                           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                             Mat (Var (Short «v6»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                                 Con NONE
                                   [Con (SOME (Short «M_success»)) [Con (SOME (Short «Tvar»)) [Var (Short «v8»)]];
                                    Var (Short «v5»)]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v4»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v4»)]; Var (Short «v5»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v19»; Pvar «v18»],
                      Fun «v17»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v19»)]; Var (Short «v17»)])
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Mat (Var (Short «v16»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v13»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v46»)];
                                                   Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                          Var (Short «v18»)]; Var (Short «v15»)])
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v12»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v9»],
                                         Con NONE
                                           [Con (SOME (Short «M_success»))
                                              [App Opapp
                                                 [App Opapp [Var (Short «tfn»); Var (Short «v13»)]; Var (Short «v9»)]];
                                            Var (Short «v11»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v10»],
                                         Con NONE
                                           [Con (SOME (Short «M_failure»)) [Var (Short «v10»)]; Var (Short «v11»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v14»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v14»)]; Var (Short «v15»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v25»],
                      Fun «v24»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst_list»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v25»)]; Var (Short «v24»)])
                           [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                             Mat (Var (Short «v23»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v20»],
                                 Con NONE
                                   [Con (SOME (Short «M_success»)) [App Opapp [Var (Short «ttup»); Var (Short «v20»)]];
                                    Var (Short «v22»)]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v21»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v21»)]; Var (Short «v22»)])])]));
                     (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v45»; Pvar «v44»],
                      Fun «v43»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst_list»); Var (Short «v46»)];
                                           Var (Short «v47»)]; Var (Short «v48»)]; Var (Short «v49»)];
                                  Var (Short «v45»)]; Var (Short «v43»)])
                           [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                             Mat (Var (Short «v42»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v39»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «lookup_st_ex»); Var (Short «v46»)];
                                                Lit (StrLit «type constructor»)]; Var (Short «v44»)]; Var (Short «v48»)];
                                       Var (Short «v41»)])
                                   [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                     Mat (Var (Short «v38»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v35»],
                                         App Opapp
                                           [Mat (Var (Short «v35»))
                                              [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                                Fun «v32»
                                                  (Mat
                                                     (App Opapp
                                                        [If
                                                           (App (Test Equal IntT)
                                                              [App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v34»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v45»)]])
                                                           (Fun «v26»
                                                              (Con NONE
                                                                 [Con (SOME (Short «M_success»)) [Con NONE []];
                                                                  Var (Short «v26»)]))
                                                           (Fun «v27»
                                                              (Con NONE
                                                                 [Con (SOME (Short «M_failure»))
                                                                    [Con NONE
                                                                       [App Opapp
                                                                          [Var (Short «recordtypeloc_err_infoseldefloc»);
                                                                           Var (Short «v46»)];
                                                                        App Strcat
                                                                          [Con (SOME (Short «::»))
                                                                             [Lit (StrLit «Type constructor »);
                                                                              Con (SOME (Short «::»))
                                                                                [App Opapp
                                                                                   [Var (Short «id_to_string»);
                                                                                    Var (Short «v44»)];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (StrLit « given »);
                                                                                    Con (SOME (Short «::»))
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Long «Int»
                                                                                               (Short «toString»));
                                                                                          App Opapp
                                                                                            [Var
                                                                                               (Long «List»
                                                                                                  (Short «length»));
                                                                                             Var (Short «v45»)]];
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit
                                                                                            (StrLit
                                                                                               « arguments, but expected »);
                                                                                          Con (SOME (Short «::»))
                                                                                            [App Opapp
                                                                                               [Var
                                                                                                  (Long «Int»
                                                                                                     (Short «toString»));
                                                                                                App Opapp
                                                                                                  [Var
                                                                                                     (Long «List»
                                                                                                        (Short «length»));
                                                                                                   Var (Short «v34»)]];
                                                                                             Con (SOME (Short «[]»)) []]]]]]]]]];
                                                                  Var (Short «v27»)])); Var (Short «v32»)])
                                                     [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                                       Mat (Var (Short «v31»))
                                                         [(Pcon (SOME (Short «M_success»)) [Pvar «v28»],
                                                           Con NONE
                                                             [Con (SOME (Short «M_success»))
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «type_subst_1»);
                                                                       App Opapp
                                                                         [Var (Short «alist_to_fmap»);
                                                                          App Opapp
                                                                            [Var (Long «List» (Short «zip»));
                                                                             Con NONE
                                                                               [Var (Short «v34»); Var (Short «v39»)]]]];
                                                                    Var (Short «v33»)]]; Var (Short «v30»)]);
                                                          (Pcon (SOME (Short «M_failure»)) [Pvar «v29»],
                                                           Con NONE
                                                             [Con (SOME (Short «M_failure»)) [Var (Short «v29»)];
                                                              Var (Short «v30»)])])]))]; Var (Short «v37»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v36»],
                                         Con NONE
                                           [Con (SOME (Short «M_failure»)) [Var (Short «v36»)]; Var (Short «v37»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v40»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v40»)]; Var (Short «v41»)])])]))])))));
     («type_name_check_subst_list»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Fun «v17»
                 (Mat (Var (Short «v17»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Fun «v1»
                        (Con NONE [Con (SOME (Short «M_success»)) [Con (SOME (Short «[]»)) []]; Var (Short «v1»)]));
                     (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                      Fun «v10»
                        (Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v13»)];
                                           Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)];
                                  Var (Short «v12»)]; Var (Short «v10»)])
                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                             Mat (Var (Short «v9»))
                               [(Pcon (SOME (Short «M_success»)) [Pvar «v6»],
                                 Mat
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «type_name_check_subst_list»); Var (Short «v13»)];
                                                   Var (Short «v14»)]; Var (Short «v15»)]; Var (Short «v16»)];
                                          Var (Short «v11»)]; Var (Short «v8»)])
                                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                     Mat (Var (Short «v5»))
                                       [(Pcon (SOME (Short «M_success»)) [Pvar «v2»],
                                         Con NONE
                                           [Con (SOME (Short «M_success»))
                                              [Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v2»)]];
                                            Var (Short «v4»)]);
                                        (Pcon (SOME (Short «M_failure»)) [Pvar «v3»],
                                         Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v3»)]; Var (Short «v4»)])])]);
                                (Pcon (SOME (Short «M_failure»)) [Pvar «v7»],
                                 Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v7»)]; Var (Short «v8»)])])]))])))))]
    «type_name_check_subst_list» -/
def type_name_check_subst_list_v : v :=
  Recclosure (merge_env inferProg_env_84 (merge_env parserProg_env_132 init_env))
    [(implode (lit "type_name_check_subst"), implode (lit "v46"),
        Fun (implode (lit "v47"))
          (Fun (implode (lit "v48"))
            (Fun (implode (lit "v49"))
              (Fun (implode (lit "v50"))
                (Mat (Ident («namespace».Short (implode (lit "v50"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                        [Pvar (implode (lit "v8"))],
                      Fun (implode (lit "v7"))
                        (Mat
                          (App Opapp
                            [If
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "member")))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v49")))])
                                (Fun (implode (lit "v1"))
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                                      Ident («namespace».Short (implode (lit "v1")))]))
                                (Fun (implode (lit "v2"))
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                        [Con none
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "v47"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Ident («namespace».Short (implode (lit "v2")))])),
                              Ident («namespace».Short (implode (lit "v7")))])
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v6"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v3"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_success"))))
                                          [Con (some («namespace».Short (implode (lit "Tvar"))))
                                              [Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v5")))]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v4"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v5")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Fun (implode (lit "v17"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v19")))],
                              Ident («namespace».Short (implode (lit "v17")))])
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              Mat (Ident («namespace».Short (implode (lit "v16"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v13"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "type_name_check_subst"))),
                                                              Ident («namespace».Short (implode (lit "v46")))],
                                                          Ident («namespace».Short (implode (lit "v47")))],
                                                      Ident («namespace».Short (implode (lit "v48")))],
                                                  Ident («namespace».Short (implode (lit "v49")))],
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v15")))])
                                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v9"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "tfn"))),
                                                                Ident («namespace».Short (implode (lit "v13")))],
                                                            Ident («namespace».Short (implode (lit "v9")))]],
                                                    Ident («namespace».Short (implode (lit "v11")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v10"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v10")))],
                                                    Ident («namespace».Short (implode (lit "v11")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v14"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v15")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                        [Pvar (implode (lit "v25"))],
                      Fun (implode (lit "v24"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst_list"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v25")))],
                              Ident («namespace».Short (implode (lit "v24")))])
                          [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                              Mat (Ident («namespace».Short (implode (lit "v23"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v20"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_success"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "ttup"))),
                                                Ident («namespace».Short (implode (lit "v20")))]],
                                        Ident («namespace».Short (implode (lit "v22")))]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v21"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v22")))])])])),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                      Fun (implode (lit "v43"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst_list"))),
                                                  Ident («namespace».Short (implode (lit "v46")))],
                                              Ident («namespace».Short (implode (lit "v47")))],
                                          Ident («namespace».Short (implode (lit "v48")))],
                                      Ident («namespace».Short (implode (lit "v49")))],
                                  Ident («namespace».Short (implode (lit "v45")))],
                              Ident («namespace».Short (implode (lit "v43")))])
                          [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                              Mat (Ident («namespace».Short (implode (lit "v42"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v39"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                                          Ident («namespace».Short (implode (lit "v46")))],
                                                      Lit (StrLit (implode (lit "type constructor")))],
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Ident («namespace».Short (implode (lit "v48")))],
                                          Ident («namespace».Short (implode (lit "v41")))])
                                      [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                          Mat (Ident («namespace».Short (implode (lit "v38"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v35"))],
                                                App Opapp
                                                  [Mat (Ident («namespace».Short (implode (lit "v35"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                          Fun (implode (lit "v32"))
                                                            (Mat
                                                              (App Opapp
                                                                [If
                                                                    (App (Test ast.Equal IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v34")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v45")))]])
                                                                    (Fun (implode (lit "v26"))
                                                                      (Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Con none []],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v26")))]))
                                                                    (Fun (implode (lit "v27"))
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
                                                                                          (implode (lit "v46")))],
                                                                                  App Strcat
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit
                                                                                            (StrLit
                                                                                              (implode
                                                                                                (lit
                                                                                                  "Type constructor "))),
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
                                                                                                        (lit "v44")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (StrLit
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          " given "))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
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
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v45")))]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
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
                                                                                                                  App
                                                                                                                    Opapp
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
                                                                                                                              "v34")))]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]]],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v27")))])),
                                                                  Ident («namespace».Short (implode (lit "v32")))])
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v31")),
                                                                      Pvar (implode (lit "v30"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                                    [(Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_success"))))
                                                                          [Pvar (implode (lit "v28"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "M_success"))))
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "type_subst_1"))),
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "alist_to_fmap"))),
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "List"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "zip")))),
                                                                                                Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v34"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v39")))]]]],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v33")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v30")))]),
                                                                      (Pcon
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "M_failure"))))
                                                                          [Pvar (implode (lit "v29"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "M_failure"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v29")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v30")))])])]))],
                                                    Ident («namespace».Short (implode (lit "v37")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v36"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v36")))],
                                                    Ident («namespace».Short (implode (lit "v37")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v40"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v40")))],
                                        Ident («namespace».Short (implode (lit "v41")))])])]))]))))),
      (implode (lit "type_name_check_subst_list"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Fun (implode (lit "v17"))
                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Fun (implode (lit "v1"))
                        (Con none
                          [Con (some («namespace».Short (implode (lit "M_success"))))
                              [Con (some («namespace».Short (implode (lit "[]")))) []],
                            Ident («namespace».Short (implode (lit "v1")))])),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Fun (implode (lit "v10"))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "type_name_check_subst"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Ident («namespace».Short (implode (lit "v14")))],
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Ident («namespace».Short (implode (lit "v10")))])
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v6"))],
                                    Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "type_name_check_subst_list"))),
                                                              Ident («namespace».Short (implode (lit "v13")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v16")))],
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v8")))])
                                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                            [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                  [Pvar (implode (lit "v2"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Ident («namespace».Short (implode (lit "v2")))]],
                                                    Ident («namespace».Short (implode (lit "v4")))]),
                                              (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Ident («namespace».Short (implode (lit "v4")))])])]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v7"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))])])]))])))))]
    (implode (lit "type_name_check_subst_list"))

/- HOL4: inferProg_env_85 =
  write «type_name_check_subst» type_name_check_subst_v
    (write «type_name_check_subst_list» type_name_check_subst_list_v inferProg_env_84) -/
def inferProg_env_85 : sem_env v :=
  write (implode (lit "type_name_check_subst")) type_name_check_subst_v
    (write (implode (lit "type_name_check_subst_list")) type_name_check_subst_list_v inferProg_env_84)

/- HOL4: infer_p_v =
  Recclosure (merge_env inferProg_env_85 (merge_env parserProg_env_132 init_env))
    [(«infer_p»,«v71»,
      Fun «v70»
        (Fun «v72»
           (Fun «v73»
              (Mat (Var (Short «v72»))
                 [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
                   Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Mat (Var (Short «v4»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                           Con NONE
                             [Con (SOME (Short «M_success»)) [Con NONE [Var (Short «v1»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v3»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v3»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v9»],
                   Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v5»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [Var (Short «v5»);
                                    Con (SOME (Short «::»))
                                      [Con NONE [Var (Short «v9»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]];
                              Var (Short «v7»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v6»)]; Var (Short «v7»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v16»],
                   Mat (Var (Short «v16»))
                     [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v10»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tint_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v11»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tchar_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v12»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tstring_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v13»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tword8_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v14»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tword64_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v15»],
                       Con NONE
                         [Con (SOME (Short «M_failure»))
                            [Con NONE
                               [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v71»)];
                                Lit (StrLit «Floats cannot be used in patterns»)]]; Var (Short «v73»)])]);
                  (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v43»; Pvar «v42»],
                   Mat (Var (Short «v43»))
                     [(Pcon (SOME (Short «None»)) [],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «infer_ps»); Var (Short «v71»)]; Var (Short «v70»)];
                                Var (Short «v42»)]; Var (Short «v73»)])
                         [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                           Mat (Var (Short «v20»))
                             [(Pcon (SOME (Short «M_success»)) [Pvar «v17»],
                               Con NONE
                                 [Con (SOME (Short «M_success»))
                                    [Con NONE
                                       [Con (SOME (Short «Infer_tapp»))
                                          [App Opapp [Var (Short «fst»); Var (Short «v17»)]; Var (Short «ttup_num»)];
                                        App Opapp [Var (Short «snd»); Var (Short «v17»)]]]; Var (Short «v19»)]);
                              (Pcon (SOME (Short «M_failure»)) [Pvar «v18»],
                               Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v18»)]; Var (Short «v19»)])])]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v41»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «lookup_st_ex»); Var (Short «v71»)];
                                      Lit (StrLit «constructor»)]; Var (Short «v41»)];
                                App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v70»)]];
                             Var (Short «v73»)])
                         [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                           Mat (Var (Short «v40»))
                             [(Pcon (SOME (Short «M_success»)) [Pvar «v37»],
                               Mat
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «infer_ps»); Var (Short «v71»)]; Var (Short «v70»)];
                                        Var (Short «v42»)]; Var (Short «v39»)])
                                 [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                   Mat (Var (Short «v36»))
                                     [(Pcon (SOME (Short «M_success»)) [Pvar «v33»],
                                       Mat
                                         (App Opapp
                                            [App Opapp
                                               [Var (Short «n_fresh_uvar»);
                                                App Opapp
                                                  [Var (Long «List» (Short «length»));
                                                   App Opapp [Var (Short «fst»); Var (Short «v37»)]]];
                                             Var (Short «v35»)])
                                         [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                           Mat (Var (Short «v32»))
                                             [(Pcon (SOME (Short «M_success»)) [Pvar «v29»],
                                               Mat
                                                 (If
                                                    (App (Test Equal IntT)
                                                       [App Opapp
                                                          [Var (Long «List» (Short «length»));
                                                           App Opapp [Var (Short «fst»); Var (Short «v33»)]];
                                                        App Opapp
                                                          [Var (Long «List» (Short «length»));
                                                           App Opapp
                                                             [Var (Short «fst»);
                                                              App Opapp [Var (Short «snd»); Var (Short «v37»)]]]])
                                                    (Con NONE
                                                       [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v31»)])
                                                    (Con NONE
                                                       [Con (SOME (Short «M_failure»))
                                                          [Con NONE
                                                             [App Opapp
                                                                [Var (Short «recordtypeloc_err_infoseldefloc»);
                                                                 Var (Short «v71»)];
                                                              App Strcat
                                                                [Con (SOME (Short «::»))
                                                                   [Lit (StrLit «Constructor »);
                                                                    Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [Var (Short «id_to_string»); Var (Short «v41»)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit « given »);
                                                                          Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var (Long «Int» (Short «toString»));
                                                                                App Opapp
                                                                                  [Var (Long «List» (Short «length»));
                                                                                   App Opapp
                                                                                     [Var (Short «fst»);
                                                                                      Var (Short «v33»)]]];
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit « arguments, but expected »);
                                                                                Con (SOME (Short «::»))
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Long «Int» (Short «toString»));
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «List» (Short «length»));
                                                                                         App Opapp
                                                                                           [Var (Short «fst»);
                                                                                            App Opapp
                                                                                              [Var (Short «snd»);
                                                                                               Var (Short «v37»)]]]];
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]];
                                                        Var (Short «v31»)]))
                                                 [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                                   Mat (Var (Short «v28»))
                                                     [(Pcon (SOME (Short «M_success»)) [Pvar «v25»],
                                                       Mat
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «add_constraints»); Var (Short «v71»)];
                                                                   App Opapp [Var (Short «fst»); Var (Short «v33»)]];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      App Opapp
                                                                        [Var (Short «infer_type_subst»);
                                                                         App Opapp
                                                                           [Var (Long «List» (Short «zip»));
                                                                            Con NONE
                                                                              [App Opapp
                                                                                 [Var (Short «fst»); Var (Short «v37»)];
                                                                               Var (Short «v29»)]]]];
                                                                   App Opapp
                                                                     [Var (Short «fst»);
                                                                      App Opapp [Var (Short «snd»); Var (Short «v37»)]]]];
                                                             Var (Short «v27»)])
                                                         [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                                           Mat (Var (Short «v24»))
                                                             [(Pcon (SOME (Short «M_success»)) [Pvar «v21»],
                                                               Con NONE
                                                                 [Con (SOME (Short «M_success»))
                                                                    [Con NONE
                                                                       [Con (SOME (Short «Infer_tapp»))
                                                                          [Var (Short «v29»);
                                                                           App Opapp
                                                                             [Var (Short «snd»);
                                                                              App Opapp
                                                                                [Var (Short «snd»); Var (Short «v37»)]]];
                                                                        App Opapp [Var (Short «snd»); Var (Short «v33»)]]];
                                                                  Var (Short «v23»)]);
                                                              (Pcon (SOME (Short «M_failure»)) [Pvar «v22»],
                                                               Con NONE
                                                                 [Con (SOME (Short «M_failure»)) [Var (Short «v22»)];
                                                                  Var (Short «v23»)])])]);
                                                      (Pcon (SOME (Short «M_failure»)) [Pvar «v26»],
                                                       Con NONE
                                                         [Con (SOME (Short «M_failure»)) [Var (Short «v26»)];
                                                          Var (Short «v27»)])])]);
                                              (Pcon (SOME (Short «M_failure»)) [Pvar «v30»],
                                               Con NONE
                                                 [Con (SOME (Short «M_failure»)) [Var (Short «v30»)]; Var (Short «v31»)])])]);
                                      (Pcon (SOME (Short «M_failure»)) [Pvar «v34»],
                                       Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v34»)]; Var (Short «v35»)])])]);
                              (Pcon (SOME (Short «M_failure»)) [Pvar «v38»],
                               Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v38»)]; Var (Short «v39»)])])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v48»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v48»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                       Mat (Var (Short «v47»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v44»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [Con (SOME (Short «Infer_tapp»))
                                      [Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «fst»); Var (Short «v44»)]; Con (SOME (Short «[]»)) []];
                                       Var (Short «tref_num»)]; App Opapp [Var (Short «snd»); Var (Short «v44»)]]];
                              Var (Short «v46»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v45»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v45»)]; Var (Short «v46»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v54»; Pvar «v53»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v54»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                       Mat (Var (Short «v52»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v49»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [App Opapp [Var (Short «fst»); Var (Short «v49»)];
                                    App ListAppend
                                      [App Opapp [Var (Short «snd»); Var (Short «v49»)];
                                       Con (SOME (Short «::»))
                                         [Con NONE [Var (Short «v53»); App Opapp [Var (Short «fst»); Var (Short «v49»)]];
                                          Con (SOME (Short «[]»)) []]]]]; Var (Short «v51»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v50»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v50»)]; Var (Short «v51»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v69»; Pvar «v68»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v69»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                       Mat (Var (Short «v67»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v64»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v71»)];
                                             Fun «v55»
                                               (App Strcat
                                                  [Con (SOME (Short «::»))
                                                     [Lit (StrLit «Type variable »);
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v55»);
                                                         Con (SOME (Short «::»))
                                                           [Lit (StrLit « found in type annotation. »);
                                                            Con (SOME (Short «::»))
                                                              [Lit
                                                                 (StrLit
                                                                    «Type variables are not supported in type annotations.»);
                                                               Con (SOME (Short «[]»)) []]]]]])];
                                          App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v70»)]];
                                       Con (SOME (Short «[]»)) []]; Var (Short «v68»)]; Var (Short «v66»)])
                             [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                               Mat (Var (Short «v63»))
                                 [(Pcon (SOME (Short «M_success»)) [Pvar «v60»],
                                   Mat
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «add_constraint»); Var (Short «v71»)];
                                               App Opapp [Var (Short «fst»); Var (Short «v64»)]];
                                            App Opapp
                                              [App Opapp [Var (Short «infer_type_subst»); Con (SOME (Short «[]»)) []];
                                               Var (Short «v60»)]]; Var (Short «v62»)])
                                     [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                                       Mat (Var (Short «v59»))
                                         [(Pcon (SOME (Short «M_success»)) [Pvar «v56»],
                                           Con NONE
                                             [Con (SOME (Short «M_success»)) [Var (Short «v64»)]; Var (Short «v58»)]);
                                          (Pcon (SOME (Short «M_failure»)) [Pvar «v57»],
                                           Con NONE
                                             [Con (SOME (Short «M_failure»)) [Var (Short «v57»)]; Var (Short «v58»)])])]);
                                  (Pcon (SOME (Short «M_failure»)) [Pvar «v61»],
                                   Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v61»)]; Var (Short «v62»)])])]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v65»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v65»)]; Var (Short «v66»)])])])]))));
     («infer_ps»,«v12»,
      Fun «v11»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE
                     [Con (SOME (Short «M_success»)) [Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]];
                      Var (Short «v14»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v12»)]; Var (Short «v11»)];
                            Var (Short «v10»)]; Var (Short «v14»)])
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v5»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «infer_ps»); Var (Short «v12»)]; Var (Short «v11»)];
                                    Var (Short «v9»)]; Var (Short «v7»)])
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Mat (Var (Short «v4»))
                                 [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                                   Con NONE
                                     [Con (SOME (Short «M_success»))
                                        [Con NONE
                                           [Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «fst»); Var (Short «v5»)];
                                               App Opapp [Var (Short «fst»); Var (Short «v1»)]];
                                            App ListAppend
                                              [App Opapp [Var (Short «snd»); Var (Short «v1»)];
                                               App Opapp [Var (Short «snd»); Var (Short «v5»)]]]]; Var (Short «v3»)]);
                                  (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                                   Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v3»)])])]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v6»)]; Var (Short «v7»)])])])]))))]
    «infer_p» -/
def infer_p_v : v :=
  Recclosure (merge_env inferProg_env_85 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_p"), implode (lit "v71"),
        Fun (implode (lit "v70"))
          (Fun (implode (lit "v72"))
            (Fun (implode (lit "v73"))
              (Mat (Ident («namespace».Short (implode (lit "v72"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v4"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v3")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v3")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [Pvar (implode (lit "v9"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v5"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v5"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Ident («namespace».Short (implode (lit "v7")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v6"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v7")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                      [Pvar (implode (lit "v16"))],
                    Mat (Ident («namespace».Short (implode (lit "v16"))))
                      [(Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                            [Pvar (implode (lit "v10"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tint_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                            [Pvar (implode (lit "v11"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tchar_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                            [Pvar (implode (lit "v12"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tstring_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                            [Pvar (implode (lit "v13"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tword8_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                            [Pvar (implode (lit "v14"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tword64_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                            [Pvar (implode (lit "v15"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                [Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                          Ident («namespace».Short (implode (lit "v71")))],
                                      Lit (StrLit (implode (lit "Floats cannot be used in patterns")))]],
                              Ident («namespace».Short (implode (lit "v73")))])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                      [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                    Mat (Ident («namespace».Short (implode (lit "v43"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "infer_ps"))),
                                            Ident («namespace».Short (implode (lit "v71")))],
                                        Ident («namespace».Short (implode (lit "v70")))],
                                    Ident («namespace».Short (implode (lit "v42")))],
                                Ident («namespace».Short (implode (lit "v73")))])
                            [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v20"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v17"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_success"))))
                                            [Con none
                                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "fst"))),
                                                          Ident («namespace».Short (implode (lit "v17")))],
                                                      Ident («namespace».Short (implode (lit "ttup_num")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                      Ident («namespace».Short (implode (lit "v17")))]]],
                                          Ident («namespace».Short (implode (lit "v19")))]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v18"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v19")))])])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v41"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                                Ident («namespace».Short (implode (lit "v71")))],
                                            Lit (StrLit (implode (lit "constructor")))],
                                        Ident («namespace».Short (implode (lit "v41")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                                        Ident («namespace».Short (implode (lit "v70")))]],
                                Ident («namespace».Short (implode (lit "v73")))])
                            [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                Mat (Ident («namespace».Short (implode (lit "v40"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v37"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "infer_ps"))),
                                                        Ident («namespace».Short (implode (lit "v71")))],
                                                    Ident («namespace».Short (implode (lit "v70")))],
                                                Ident («namespace».Short (implode (lit "v42")))],
                                            Ident («namespace».Short (implode (lit "v39")))])
                                        [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                            Mat (Ident («namespace».Short (implode (lit "v36"))))
                                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                    [Pvar (implode (lit "v33"))],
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
                                                                    Ident («namespace».Short (implode (lit "v37")))]]],
                                                        Ident («namespace».Short (implode (lit "v35")))])
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                                [Pvar (implode (lit "v29"))],
                                                              Mat
                                                                (If
                                                                  (App (Test ast.Equal IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "fst"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v33")))]],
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
                                                                                      (implode (lit "v37")))]]]])
                                                                  (Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_success"))))
                                                                        [Con none []],
                                                                      Ident («namespace».Short (implode (lit "v31")))])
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
                                                                                      (implode (lit "v71")))],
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
                                                                                                    (lit "v41")))],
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
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "fst"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v33")))]]],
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
                                                                                                                                  "v37")))]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]],
                                                                      Ident («namespace».Short (implode (lit "v31")))]))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v28")),
                                                                        Pvar (implode (lit "v27"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v28"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Pvar (implode (lit "v25"))],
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
                                                                                                (implode (lit "v71")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "fst"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v33")))]],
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
                                                                                                                    "v37")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v29")))]]]],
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
                                                                                                      (lit "v37")))]]]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v27")))])
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v24")),
                                                                                    Pvar (implode (lit "v23"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_success"))))
                                                                                        [Pvar (implode (lit "v21"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Con none
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Infer_tapp"))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v29"))),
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
                                                                                                                      "v37")))]]],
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
                                                                                                              "v33")))]]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v23")))]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_failure"))))
                                                                                        [Pvar (implode (lit "v22"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v22")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v23")))])])]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_failure"))))
                                                                            [Pvar (implode (lit "v26"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v26")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v27")))])])]),
                                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                                [Pvar (implode (lit "v30"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Ident («namespace».Short (implode (lit "v30")))],
                                                                  Ident («namespace».Short (implode (lit "v31")))])])]),
                                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Pvar (implode (lit "v34"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Ident («namespace».Short (implode (lit "v34")))],
                                                      Ident («namespace».Short (implode (lit "v35")))])])]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v38"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))])])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                      [Pvar (implode (lit "v48"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v48")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                          Mat (Ident («namespace».Short (implode (lit "v47"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v44"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "fst"))),
                                                        Ident («namespace».Short (implode (lit "v44")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Ident («namespace».Short (implode (lit "tref_num")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                Ident («namespace».Short (implode (lit "v44")))]]],
                                    Ident («namespace».Short (implode (lit "v46")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v45"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v45")))],
                                    Ident («namespace».Short (implode (lit "v46")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v54")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                          Mat (Ident («namespace».Short (implode (lit "v52"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v49"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                Ident («namespace».Short (implode (lit "v49")))],
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                    Ident («namespace».Short (implode (lit "v49")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v53"))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "fst"))),
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Ident («namespace».Short (implode (lit "v51")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v50"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v50")))],
                                    Ident («namespace».Short (implode (lit "v51")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                      [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v69")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                          Mat (Ident («namespace».Short (implode (lit "v67"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v64"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "type_name_check_subst"))),
                                                          Ident («namespace».Short (implode (lit "v71")))],
                                                      Fun (implode (lit "v55"))
                                                        (App Strcat
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "Type variable "))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v55"))),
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
                                                      Ident («namespace».Short (implode (lit "v70")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v68")))],
                                      Ident («namespace».Short (implode (lit "v66")))])
                                  [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                      Mat (Ident («namespace».Short (implode (lit "v63"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v60"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                              Ident («namespace».Short (implode (lit "v71")))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "fst"))),
                                                              Ident («namespace».Short (implode (lit "v64")))]],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "infer_type_subst"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Ident («namespace».Short (implode (lit "v60")))]],
                                                  Ident («namespace».Short (implode (lit "v62")))])
                                              [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v59"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v56"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_success"))))
                                                              [Ident («namespace».Short (implode (lit "v64")))],
                                                            Ident («namespace».Short (implode (lit "v58")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v57"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v57")))],
                                                            Ident («namespace».Short (implode (lit "v58")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v61"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v61")))],
                                                Ident («namespace».Short (implode (lit "v62")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v65"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v65")))],
                                    Ident («namespace».Short (implode (lit "v66")))])])])])))),
      (implode (lit "infer_ps"), implode (lit "v12"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "M_success"))))
                          [Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Ident («namespace».Short (implode (lit "v14")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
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
                                                [Ident («namespace».Short (implode (lit "infer_ps"))),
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
                                                  [Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v5")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v1")))]],
                                                        App ListAppend
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                                Ident («namespace».Short (implode (lit "v5")))]]]],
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
                                    Ident («namespace».Short (implode (lit "v7")))])])])]))))]
    (implode (lit "infer_p"))

/- HOL4: infer_ps_v =
  Recclosure (merge_env inferProg_env_85 (merge_env parserProg_env_132 init_env))
    [(«infer_p»,«v71»,
      Fun «v70»
        (Fun «v72»
           (Fun «v73»
              (Mat (Var (Short «v72»))
                 [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
                   Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Mat (Var (Short «v4»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                           Con NONE
                             [Con (SOME (Short «M_success»)) [Con NONE [Var (Short «v1»); Con (SOME (Short «[]»)) []]];
                              Var (Short «v3»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v3»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v9»],
                   Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v5»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [Var (Short «v5»);
                                    Con (SOME (Short «::»))
                                      [Con NONE [Var (Short «v9»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]];
                              Var (Short «v7»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v6»)]; Var (Short «v7»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v16»],
                   Mat (Var (Short «v16»))
                     [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v10»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tint_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v11»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tchar_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v12»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tstring_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v13»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tword8_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v14»],
                       Con NONE
                         [Con (SOME (Short «M_success»))
                            [Con NONE
                               [Con (SOME (Short «Infer_tapp»)) [Con (SOME (Short «[]»)) []; Var (Short «tword64_num»)];
                                Con (SOME (Short «[]»)) []]]; Var (Short «v73»)]);
                      (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v15»],
                       Con NONE
                         [Con (SOME (Short «M_failure»))
                            [Con NONE
                               [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v71»)];
                                Lit (StrLit «Floats cannot be used in patterns»)]]; Var (Short «v73»)])]);
                  (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v43»; Pvar «v42»],
                   Mat (Var (Short «v43»))
                     [(Pcon (SOME (Short «None»)) [],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «infer_ps»); Var (Short «v71»)]; Var (Short «v70»)];
                                Var (Short «v42»)]; Var (Short «v73»)])
                         [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                           Mat (Var (Short «v20»))
                             [(Pcon (SOME (Short «M_success»)) [Pvar «v17»],
                               Con NONE
                                 [Con (SOME (Short «M_success»))
                                    [Con NONE
                                       [Con (SOME (Short «Infer_tapp»))
                                          [App Opapp [Var (Short «fst»); Var (Short «v17»)]; Var (Short «ttup_num»)];
                                        App Opapp [Var (Short «snd»); Var (Short «v17»)]]]; Var (Short «v19»)]);
                              (Pcon (SOME (Short «M_failure»)) [Pvar «v18»],
                               Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v18»)]; Var (Short «v19»)])])]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v41»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «lookup_st_ex»); Var (Short «v71»)];
                                      Lit (StrLit «constructor»)]; Var (Short «v41»)];
                                App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v70»)]];
                             Var (Short «v73»)])
                         [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                           Mat (Var (Short «v40»))
                             [(Pcon (SOME (Short «M_success»)) [Pvar «v37»],
                               Mat
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «infer_ps»); Var (Short «v71»)]; Var (Short «v70»)];
                                        Var (Short «v42»)]; Var (Short «v39»)])
                                 [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                   Mat (Var (Short «v36»))
                                     [(Pcon (SOME (Short «M_success»)) [Pvar «v33»],
                                       Mat
                                         (App Opapp
                                            [App Opapp
                                               [Var (Short «n_fresh_uvar»);
                                                App Opapp
                                                  [Var (Long «List» (Short «length»));
                                                   App Opapp [Var (Short «fst»); Var (Short «v37»)]]];
                                             Var (Short «v35»)])
                                         [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                           Mat (Var (Short «v32»))
                                             [(Pcon (SOME (Short «M_success»)) [Pvar «v29»],
                                               Mat
                                                 (If
                                                    (App (Test Equal IntT)
                                                       [App Opapp
                                                          [Var (Long «List» (Short «length»));
                                                           App Opapp [Var (Short «fst»); Var (Short «v33»)]];
                                                        App Opapp
                                                          [Var (Long «List» (Short «length»));
                                                           App Opapp
                                                             [Var (Short «fst»);
                                                              App Opapp [Var (Short «snd»); Var (Short «v37»)]]]])
                                                    (Con NONE
                                                       [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v31»)])
                                                    (Con NONE
                                                       [Con (SOME (Short «M_failure»))
                                                          [Con NONE
                                                             [App Opapp
                                                                [Var (Short «recordtypeloc_err_infoseldefloc»);
                                                                 Var (Short «v71»)];
                                                              App Strcat
                                                                [Con (SOME (Short «::»))
                                                                   [Lit (StrLit «Constructor »);
                                                                    Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [Var (Short «id_to_string»); Var (Short «v41»)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (StrLit « given »);
                                                                          Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var (Long «Int» (Short «toString»));
                                                                                App Opapp
                                                                                  [Var (Long «List» (Short «length»));
                                                                                   App Opapp
                                                                                     [Var (Short «fst»);
                                                                                      Var (Short «v33»)]]];
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (StrLit « arguments, but expected »);
                                                                                Con (SOME (Short «::»))
                                                                                  [App Opapp
                                                                                     [Var
                                                                                        (Long «Int» (Short «toString»));
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «List» (Short «length»));
                                                                                         App Opapp
                                                                                           [Var (Short «fst»);
                                                                                            App Opapp
                                                                                              [Var (Short «snd»);
                                                                                               Var (Short «v37»)]]]];
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]];
                                                        Var (Short «v31»)]))
                                                 [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                                   Mat (Var (Short «v28»))
                                                     [(Pcon (SOME (Short «M_success»)) [Pvar «v25»],
                                                       Mat
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «add_constraints»); Var (Short «v71»)];
                                                                   App Opapp [Var (Short «fst»); Var (Short «v33»)]];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var (Long «List» (Short «map»));
                                                                      App Opapp
                                                                        [Var (Short «infer_type_subst»);
                                                                         App Opapp
                                                                           [Var (Long «List» (Short «zip»));
                                                                            Con NONE
                                                                              [App Opapp
                                                                                 [Var (Short «fst»); Var (Short «v37»)];
                                                                               Var (Short «v29»)]]]];
                                                                   App Opapp
                                                                     [Var (Short «fst»);
                                                                      App Opapp [Var (Short «snd»); Var (Short «v37»)]]]];
                                                             Var (Short «v27»)])
                                                         [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                                           Mat (Var (Short «v24»))
                                                             [(Pcon (SOME (Short «M_success»)) [Pvar «v21»],
                                                               Con NONE
                                                                 [Con (SOME (Short «M_success»))
                                                                    [Con NONE
                                                                       [Con (SOME (Short «Infer_tapp»))
                                                                          [Var (Short «v29»);
                                                                           App Opapp
                                                                             [Var (Short «snd»);
                                                                              App Opapp
                                                                                [Var (Short «snd»); Var (Short «v37»)]]];
                                                                        App Opapp [Var (Short «snd»); Var (Short «v33»)]]];
                                                                  Var (Short «v23»)]);
                                                              (Pcon (SOME (Short «M_failure»)) [Pvar «v22»],
                                                               Con NONE
                                                                 [Con (SOME (Short «M_failure»)) [Var (Short «v22»)];
                                                                  Var (Short «v23»)])])]);
                                                      (Pcon (SOME (Short «M_failure»)) [Pvar «v26»],
                                                       Con NONE
                                                         [Con (SOME (Short «M_failure»)) [Var (Short «v26»)];
                                                          Var (Short «v27»)])])]);
                                              (Pcon (SOME (Short «M_failure»)) [Pvar «v30»],
                                               Con NONE
                                                 [Con (SOME (Short «M_failure»)) [Var (Short «v30»)]; Var (Short «v31»)])])]);
                                      (Pcon (SOME (Short «M_failure»)) [Pvar «v34»],
                                       Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v34»)]; Var (Short «v35»)])])]);
                              (Pcon (SOME (Short «M_failure»)) [Pvar «v38»],
                               Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v38»)]; Var (Short «v39»)])])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v48»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v48»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                       Mat (Var (Short «v47»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v44»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [Con (SOME (Short «Infer_tapp»))
                                      [Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «fst»); Var (Short «v44»)]; Con (SOME (Short «[]»)) []];
                                       Var (Short «tref_num»)]; App Opapp [Var (Short «snd»); Var (Short «v44»)]]];
                              Var (Short «v46»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v45»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v45»)]; Var (Short «v46»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v54»; Pvar «v53»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v54»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                       Mat (Var (Short «v52»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v49»],
                           Con NONE
                             [Con (SOME (Short «M_success»))
                                [Con NONE
                                   [App Opapp [Var (Short «fst»); Var (Short «v49»)];
                                    App ListAppend
                                      [App Opapp [Var (Short «snd»); Var (Short «v49»)];
                                       Con (SOME (Short «::»))
                                         [Con NONE [Var (Short «v53»); App Opapp [Var (Short «fst»); Var (Short «v49»)]];
                                          Con (SOME (Short «[]»)) []]]]]; Var (Short «v51»)]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v50»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v50»)]; Var (Short «v51»)])])]);
                  (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v69»; Pvar «v68»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v71»)]; Var (Short «v70»)];
                            Var (Short «v69»)]; Var (Short «v73»)])
                     [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                       Mat (Var (Short «v67»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v64»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «type_name_check_subst»); Var (Short «v71»)];
                                             Fun «v55»
                                               (App Strcat
                                                  [Con (SOME (Short «::»))
                                                     [Lit (StrLit «Type variable »);
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v55»);
                                                         Con (SOME (Short «::»))
                                                           [Lit (StrLit « found in type annotation. »);
                                                            Con (SOME (Short «::»))
                                                              [Lit
                                                                 (StrLit
                                                                    «Type variables are not supported in type annotations.»);
                                                               Con (SOME (Short «[]»)) []]]]]])];
                                          App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v70»)]];
                                       Con (SOME (Short «[]»)) []]; Var (Short «v68»)]; Var (Short «v66»)])
                             [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                               Mat (Var (Short «v63»))
                                 [(Pcon (SOME (Short «M_success»)) [Pvar «v60»],
                                   Mat
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «add_constraint»); Var (Short «v71»)];
                                               App Opapp [Var (Short «fst»); Var (Short «v64»)]];
                                            App Opapp
                                              [App Opapp [Var (Short «infer_type_subst»); Con (SOME (Short «[]»)) []];
                                               Var (Short «v60»)]]; Var (Short «v62»)])
                                     [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                                       Mat (Var (Short «v59»))
                                         [(Pcon (SOME (Short «M_success»)) [Pvar «v56»],
                                           Con NONE
                                             [Con (SOME (Short «M_success»)) [Var (Short «v64»)]; Var (Short «v58»)]);
                                          (Pcon (SOME (Short «M_failure»)) [Pvar «v57»],
                                           Con NONE
                                             [Con (SOME (Short «M_failure»)) [Var (Short «v57»)]; Var (Short «v58»)])])]);
                                  (Pcon (SOME (Short «M_failure»)) [Pvar «v61»],
                                   Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v61»)]; Var (Short «v62»)])])]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v65»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v65»)]; Var (Short «v66»)])])])]))));
     («infer_ps»,«v12»,
      Fun «v11»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE
                     [Con (SOME (Short «M_success»)) [Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]];
                      Var (Short «v14»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                   Mat
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «infer_p»); Var (Short «v12»)]; Var (Short «v11»)];
                            Var (Short «v10»)]; Var (Short «v14»)])
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       Mat (Var (Short «v8»))
                         [(Pcon (SOME (Short «M_success»)) [Pvar «v5»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp [App Opapp [Var (Short «infer_ps»); Var (Short «v12»)]; Var (Short «v11»)];
                                    Var (Short «v9»)]; Var (Short «v7»)])
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Mat (Var (Short «v4»))
                                 [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                                   Con NONE
                                     [Con (SOME (Short «M_success»))
                                        [Con NONE
                                           [Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «fst»); Var (Short «v5»)];
                                               App Opapp [Var (Short «fst»); Var (Short «v1»)]];
                                            App ListAppend
                                              [App Opapp [Var (Short «snd»); Var (Short «v1»)];
                                               App Opapp [Var (Short «snd»); Var (Short «v5»)]]]]; Var (Short «v3»)]);
                                  (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                                   Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v3»)])])]);
                          (Pcon (SOME (Short «M_failure»)) [Pvar «v6»],
                           Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v6»)]; Var (Short «v7»)])])])]))))]
    «infer_ps» -/
def infer_ps_v : v :=
  Recclosure (merge_env inferProg_env_85 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_p"), implode (lit "v71"),
        Fun (implode (lit "v70"))
          (Fun (implode (lit "v72"))
            (Fun (implode (lit "v73"))
              (Mat (Ident («namespace».Short (implode (lit "v72"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v4"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v3")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v3")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [Pvar (implode (lit "v9"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v5"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v5"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Ident («namespace».Short (implode (lit "v7")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v6"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v7")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                      [Pvar (implode (lit "v16"))],
                    Mat (Ident («namespace».Short (implode (lit "v16"))))
                      [(Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                            [Pvar (implode (lit "v10"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tint_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                            [Pvar (implode (lit "v11"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tchar_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                            [Pvar (implode (lit "v12"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tstring_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                            [Pvar (implode (lit "v13"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tword8_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                            [Pvar (implode (lit "v14"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                          Ident («namespace».Short (implode (lit "tword64_num")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v73")))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                            [Pvar (implode (lit "v15"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                [Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                          Ident («namespace».Short (implode (lit "v71")))],
                                      Lit (StrLit (implode (lit "Floats cannot be used in patterns")))]],
                              Ident («namespace».Short (implode (lit "v73")))])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                      [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                    Mat (Ident («namespace».Short (implode (lit "v43"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "infer_ps"))),
                                            Ident («namespace».Short (implode (lit "v71")))],
                                        Ident («namespace».Short (implode (lit "v70")))],
                                    Ident («namespace».Short (implode (lit "v42")))],
                                Ident («namespace».Short (implode (lit "v73")))])
                            [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v20"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v17"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_success"))))
                                            [Con none
                                                [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "fst"))),
                                                          Ident («namespace».Short (implode (lit "v17")))],
                                                      Ident («namespace».Short (implode (lit "ttup_num")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "snd"))),
                                                      Ident («namespace».Short (implode (lit "v17")))]]],
                                          Ident («namespace».Short (implode (lit "v19")))]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v18"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v19")))])])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v41"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lookup_st_ex"))),
                                                Ident («namespace».Short (implode (lit "v71")))],
                                            Lit (StrLit (implode (lit "constructor")))],
                                        Ident («namespace».Short (implode (lit "v41")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                                        Ident («namespace».Short (implode (lit "v70")))]],
                                Ident («namespace».Short (implode (lit "v73")))])
                            [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                Mat (Ident («namespace».Short (implode (lit "v40"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v37"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "infer_ps"))),
                                                        Ident («namespace».Short (implode (lit "v71")))],
                                                    Ident («namespace».Short (implode (lit "v70")))],
                                                Ident («namespace».Short (implode (lit "v42")))],
                                            Ident («namespace».Short (implode (lit "v39")))])
                                        [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                            Mat (Ident («namespace».Short (implode (lit "v36"))))
                                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                    [Pvar (implode (lit "v33"))],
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
                                                                    Ident («namespace».Short (implode (lit "v37")))]]],
                                                        Ident («namespace».Short (implode (lit "v35")))])
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                                [Pvar (implode (lit "v29"))],
                                                              Mat
                                                                (If
                                                                  (App (Test ast.Equal IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "length")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "fst"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v33")))]],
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
                                                                                      (implode (lit "v37")))]]]])
                                                                  (Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short
                                                                            (implode (lit "M_success"))))
                                                                        [Con none []],
                                                                      Ident («namespace».Short (implode (lit "v31")))])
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
                                                                                      (implode (lit "v71")))],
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
                                                                                                    (lit "v41")))],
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
                                                                                                          App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "fst"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v33")))]]],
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
                                                                                                                                  "v37")))]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]],
                                                                      Ident («namespace».Short (implode (lit "v31")))]))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v28")),
                                                                        Pvar (implode (lit "v27"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v28"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_success"))))
                                                                            [Pvar (implode (lit "v25"))],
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
                                                                                                (implode (lit "v71")))],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "fst"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v33")))]],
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
                                                                                                                    "v37")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v29")))]]]],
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
                                                                                                      (lit "v37")))]]]],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v27")))])
                                                                            [(Pcon none
                                                                                  [Pvar (implode (lit "v24")),
                                                                                    Pvar (implode (lit "v23"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v24"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_success"))))
                                                                                        [Pvar (implode (lit "v21"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_success"))))
                                                                                            [Con none
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Infer_tapp"))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v29"))),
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
                                                                                                                      "v37")))]]],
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
                                                                                                              "v33")))]]],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v23")))]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "M_failure"))))
                                                                                        [Pvar (implode (lit "v22"))],
                                                                                      Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "M_failure"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v22")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "v23")))])])]),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "M_failure"))))
                                                                            [Pvar (implode (lit "v26"))],
                                                                          Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "M_failure"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v26")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v27")))])])]),
                                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                                [Pvar (implode (lit "v30"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Short (implode (lit "M_failure"))))
                                                                    [Ident («namespace».Short (implode (lit "v30")))],
                                                                  Ident («namespace».Short (implode (lit "v31")))])])]),
                                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Pvar (implode (lit "v34"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Ident («namespace».Short (implode (lit "v34")))],
                                                      Ident («namespace».Short (implode (lit "v35")))])])]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v38"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v38")))],
                                          Ident («namespace».Short (implode (lit "v39")))])])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                      [Pvar (implode (lit "v48"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v48")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                          Mat (Ident («namespace».Short (implode (lit "v47"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v44"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "fst"))),
                                                        Ident («namespace».Short (implode (lit "v44")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Ident («namespace».Short (implode (lit "tref_num")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                Ident («namespace».Short (implode (lit "v44")))]]],
                                    Ident («namespace».Short (implode (lit "v46")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v45"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v45")))],
                                    Ident («namespace».Short (implode (lit "v46")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v54")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                          Mat (Ident («namespace».Short (implode (lit "v52"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v49"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_success"))))
                                      [Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                Ident («namespace».Short (implode (lit "v49")))],
                                            App ListAppend
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                    Ident («namespace».Short (implode (lit "v49")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v53"))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "fst"))),
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Ident («namespace».Short (implode (lit "v51")))]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v50"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v50")))],
                                    Ident («namespace».Short (implode (lit "v51")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                      [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v70")))],
                              Ident («namespace».Short (implode (lit "v69")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                          Mat (Ident («namespace».Short (implode (lit "v67"))))
                            [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v64"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "type_name_check_subst"))),
                                                          Ident («namespace».Short (implode (lit "v71")))],
                                                      Fun (implode (lit "v55"))
                                                        (App Strcat
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (StrLit (implode (lit "Type variable "))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v55"))),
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
                                                      Ident («namespace».Short (implode (lit "v70")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Ident («namespace».Short (implode (lit "v68")))],
                                      Ident («namespace».Short (implode (lit "v66")))])
                                  [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                      Mat (Ident («namespace».Short (implode (lit "v63"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v60"))],
                                            Mat
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "add_constraint"))),
                                                              Ident («namespace».Short (implode (lit "v71")))],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "fst"))),
                                                              Ident («namespace».Short (implode (lit "v64")))]],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short (implode (lit "infer_type_subst"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Ident («namespace».Short (implode (lit "v60")))]],
                                                  Ident («namespace».Short (implode (lit "v62")))])
                                              [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v59"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                          [Pvar (implode (lit "v56"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_success"))))
                                                              [Ident («namespace».Short (implode (lit "v64")))],
                                                            Ident («namespace».Short (implode (lit "v58")))]),
                                                      (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                          [Pvar (implode (lit "v57"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                              [Ident («namespace».Short (implode (lit "v57")))],
                                                            Ident («namespace».Short (implode (lit "v58")))])])]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v61"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                  [Ident («namespace».Short (implode (lit "v61")))],
                                                Ident («namespace».Short (implode (lit "v62")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v65"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                                      [Ident («namespace».Short (implode (lit "v65")))],
                                    Ident («namespace».Short (implode (lit "v66")))])])])])))),
      (implode (lit "infer_ps"), implode (lit "v12"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "M_success"))))
                          [Con none
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Ident («namespace».Short (implode (lit "v14")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "infer_p"))),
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
                                                [Ident («namespace».Short (implode (lit "infer_ps"))),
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
                                                  [Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v5")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                                Ident («namespace».Short (implode (lit "v1")))]],
                                                        App ListAppend
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "snd"))),
                                                                Ident («namespace».Short (implode (lit "v5")))]]]],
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
                                    Ident («namespace».Short (implode (lit "v7")))])])])]))))]
    (implode (lit "infer_ps"))

/- HOL4: inferProg_env_86 = write «infer_p» infer_p_v (write «infer_ps» infer_ps_v inferProg_env_85) -/
def inferProg_env_86 : sem_env v :=
  write (implode (lit "infer_p")) infer_p_v (write (implode (lit "infer_ps")) infer_ps_v inferProg_env_85)

/- HOL4: ienv_con_arity_v =
  Closure (merge_env inferProg_env_86 (merge_env parserProg_env_132 init_env)) «v7»
    (Fun «v6»
       (Mat
          (App Opapp
             [App Opapp
                [Var (Long «from_cakeProg» (Short «namespace_nslookup»));
                 App Opapp [Var (Short «recordtypeinf_envseldefinf_c»); Var (Short «v7»)]]; Var (Short «v6»)])
          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
           (Pcon (SOME (Short «Some»)) [Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)])])])])) -/
def ienv_con_arity_v : v :=
  Closure (merge_env inferProg_env_86 (merge_env parserProg_env_132 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_cakeProg"))
                    («namespace».Short (implode (lit "namespace_nslookup")))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_c"))),
                    Ident («namespace».Short (implode (lit "v7")))]],
            Ident («namespace».Short (implode (lit "v6")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v2")))])])])]))

/- HOL4: inferProg_env_87 = write «ienv_con_arity» ienv_con_arity_v inferProg_env_86 -/
def inferProg_env_87 : sem_env v := write (implode (lit "ienv_con_arity")) ienv_con_arity_v inferProg_env_86

/- HOL4: infer_shape_v =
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
    «infer_shape» -/
def infer_shape_v : v :=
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
    (implode (lit "infer_shape"))

end inferProg
