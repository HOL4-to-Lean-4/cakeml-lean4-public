import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg1
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_bvlProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality Fun Geq Gt Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Plit Pvar RoundDown StrLit Test arith div_round lop op opb pat prim_type test)
open backend_common (bvl_num_stubs bvl_to_bvi_namespaces cons_tag false_tag nil_tag true_tag)
open bvi_tailrec (assoc_op dummy v_ty)
open bvi_tmc (CallBlock RCall call_block)
open bvl_to_bvi (AllocGlobal_code ConcatByte_code ConcatByte_location FromListByte_code FromListByte_location InitGlobals_max ListLength_code ListLength_location SumListLength_code SumListLength_location ToListByte_code ToListByte_location)
open db_vars (Shift Var db_var_set)
open explorerProg (BVI_EXP_TYPE)
open from_bviProg (from_bviProg_env_21)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: bvi_let_compile_v =
  Recclosure (merge_env from_bvlProg_env_55 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_let_compile»,«v35»,
      Fun «v36»
        (Fun «v37»
           (Mat (Var (Short «v37»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v34»; Pvar «v33»],
                Mat (Var (Short «v33»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v34»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v2»],
                        Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v2»)]; Var (Short «v35»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                 [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v36»)]];
                               Con (SOME (Short «[]»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                 [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]];
                               Con (SOME (Short «[]»)) []])]);
                       (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «If_3»)))
                             [App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v12»; Pvar «v11»],
                        Let (SOME «v10») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v12»)])
                          (If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                 Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]])
                             (Let (SOME «v9») (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                (If
                                   (App Equality
                                      [Var (Short «v11»);
                                       Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v9»)]])
                                   (Let (SOME «v7»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)];
                                             Var (Short «v36»)];
                                          App Opapp [Var (Long «List» (Short «front»)); Var (Short «v12»)]])
                                      (Con (SOME (Short «::»))
                                         [Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                            [Var (Short «v7»);
                                             App Opapp
                                               [Var (Long «List» (Short «hd»));
                                                App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «bvi_let_compile»);
                                                         App Opapp
                                                           [App Opapp
                                                              [Var (Long «List» (Short «map»));
                                                               Fun «v6»
                                                                 (App (Arith Add IntT)
                                                                    [Var (Short «v9»); Var (Short «v6»)])];
                                                            Var (Short «v35»)]];
                                                      App (Arith Add IntT) [Var (Short «v36»); Var (Short «v9»)]];
                                                   Con (SOME (Short «::»))
                                                     [App Opapp [Var (Long «List» (Short «last»)); Var (Short «v12»)];
                                                      Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]))
                                   (Let (SOME «v8»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)];
                                             Var (Short «v36»)]; Var (Short «v12»)])
                                      (Con (SOME (Short «::»))
                                         [Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Long «List» (Short «map»)); Var (Short «bvi_let_delete_var»)];
                                                Var (Short «v8»)];
                                             App Opapp
                                               [Var (Long «List» (Short «hd»));
                                                App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «bvi_let_compile»);
                                                         App ListAppend
                                                           [App Opapp
                                                              [Var (Short «bvi_let_extract_list»); Var (Short «v8»)];
                                                            Var (Short «v35»)]]; Var (Short «v36»)];
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v11»); Con (SOME (Short «[]»)) []]]]];
                                          Con (SOME (Short «[]»)) []]))))));
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v13»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Raise_3»)))
                             [App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v14»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Tick_3»)))
                             [App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                          [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Call_3»)))
                             [Var (Short «v19»); Var (Short «v18»);
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                 Var (Short «v17»)];
                              Mat (Var (Short «v16»))
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                                  Con (SOME (Short «Some»))
                                    [App Opapp
                                       [Var (Long «List» (Short «hd»));
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «bvi_let_compile»);
                                                 Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v35»)]];
                                              Var (Short «v36»)];
                                           Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]]])]];
                           Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v22»; Pvar «v21»],
                        Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v21»)]; Var (Short «v35»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Force_2»)))
                                 [Var (Short «v22»); App (Arith Add IntT) [Var (Short «v21»); Var (Short «v36»)]];
                               Con (SOME (Short «[]»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v20»],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Force_2»)))
                                 [Var (Short «v22»); App (Arith Add IntT) [Var (Short «v21»); Var (Short «v20»)]];
                               Con (SOME (Short «[]»)) []])]);
                       (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v24»; Pvar «v23»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                             [Var (Short «v24»);
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                 Var (Short «v23»)]]; Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                          [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Letcall»)))
                             [Var (Short «v29»); Var (Short «v28»); Var (Short «v27»);
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                 Var (Short «v26»)];
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «bvi_let_compile»);
                                          App ListAppend
                                            [App Opapp
                                               [App Opapp [Var (Short «rich_list_replicate_4»); Var (Short «v29»)];
                                                Lit (IntLit 0)]; Var (Short «v35»)]]; Var (Short «v36»)];
                                    Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v30»],
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Return_2»)))
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                                 Var (Short «v30»)]]; Con (SOME (Short «[]»)) []])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v32»; Pvar «v31»],
                    App ListAppend
                      [App Opapp
                         [App Opapp [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                          Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «bvi_let_compile»); Var (Short «v35»)]; Var (Short «v36»)];
                          Con (SOME (Short «::»)) [Var (Short «v32»); Var (Short «v31»)]]])])])))] «bvi_let_compile» -/
def bvi_let_compile_v : v :=
  Recclosure (merge_env from_bvlProg_env_55 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_let_compile"), implode (lit "v35"),
        Fun (implode (lit "v36"))
          (Fun (implode (lit "v37"))
            (Mat (Ident («namespace».Short (implode (lit "v37"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v34"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [Pvar (implode (lit "v2"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "list_oel_3"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v35")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v36")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Ident («namespace».Short (implode (lit "v1")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_3")))))
                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "If_3")))))
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_2")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              Let (some (implode (lit "v10")))
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v12")))])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v36")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v11"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (Let (some (implode (lit "v9")))
                                    (App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 1))])
                                    (If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v11"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Ident («namespace».Short (implode (lit "v9")))]])
                                      (Let (some (implode (lit "v7")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                    Ident («namespace».Short (implode (lit "v35")))],
                                                Ident («namespace».Short (implode (lit "v36")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "front")))),
                                                Ident («namespace».Short (implode (lit "v12")))]])
                                        (Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_let_compile"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "map")))),
                                                                        Fun (implode (lit "v6"))
                                                                          (App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v9"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6")))])],
                                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                                            App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                                Ident («namespace».Short (implode (lit "v9")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "last")))),
                                                                Ident («namespace».Short (implode (lit "v12")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]))
                                      (Let (some (implode (lit "v8")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                    Ident («namespace».Short (implode (lit "v35")))],
                                                Ident («namespace».Short (implode (lit "v36")))],
                                            Ident («namespace».Short (implode (lit "v12")))])
                                        (Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "bvi_let_delete_var")))],
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_let_compile"))),
                                                                App ListAppend
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "bvi_let_extract_list"))),
                                                                        Ident («namespace».Short (implode (lit "v8")))],
                                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                                            Ident («namespace».Short (implode (lit "v36")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []])))))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_3")))))
                                [Pvar (implode (lit "v13"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Raise_3")))))
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v13"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_3")))))
                                [Pvar (implode (lit "v14"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Tick_3")))))
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v14"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
                                  Pvar (implode (lit "v16"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Call_3")))))
                                    [Ident («namespace».Short (implode (lit "v19"))),
                                      Ident («namespace».Short (implode (lit "v18"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                  Ident («namespace».Short (implode (lit "v35")))],
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Mat (Ident («namespace».Short (implode (lit "v16"))))
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v15"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "bvi_let_compile"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Ident («namespace».Short (implode (lit "v35")))]],
                                                            Ident («namespace».Short (implode (lit "v36")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v15"))),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]])]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_2")))))
                                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "list_oel_3"))),
                                        Ident («namespace».Short (implode (lit "v21")))],
                                    Ident («namespace».Short (implode (lit "v35")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Force_2")))))
                                          [Ident («namespace».Short (implode (lit "v22"))),
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v21"))),
                                                Ident («namespace».Short (implode (lit "v36")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v20"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Force_2")))))
                                          [Ident («namespace».Short (implode (lit "v22"))),
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v21"))),
                                                Ident («namespace».Short (implode (lit "v20")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Ident («namespace».Short (implode (lit "v24"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                  Ident («namespace».Short (implode (lit "v35")))],
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v23")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Letcall")))))
                                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                                  Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Letcall")))))
                                    [Ident («namespace».Short (implode (lit "v29"))),
                                      Ident («namespace».Short (implode (lit "v28"))),
                                      Ident («namespace».Short (implode (lit "v27"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                  Ident («namespace».Short (implode (lit "v35")))],
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v26")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                      App ListAppend
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "rich_list_replicate_4"))),
                                                                  Ident («namespace».Short (implode (lit "v29")))],
                                                              Lit (IntLit (int_of_num 0))],
                                                          Ident («namespace».Short (implode (lit "v35")))]],
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Return_2")))))
                                [Pvar (implode (lit "v30"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Return_2")))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                                  Ident («namespace».Short (implode (lit "v35")))],
                                              Ident («namespace».Short (implode (lit "v36")))],
                                          Ident («namespace».Short (implode (lit "v30")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        App ListAppend
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                        Ident («namespace».Short (implode (lit "v35")))],
                                    Ident («namespace».Short (implode (lit "v36")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v34"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                                        Ident («namespace».Short (implode (lit "v35")))],
                                    Ident («namespace».Short (implode (lit "v36")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v32"))),
                                    Ident («namespace».Short (implode (lit "v31")))]]])])])))]
    (implode (lit "bvi_let_compile"))

/- HOL4: from_bvlProg_env_56 = write «bvi_let_compile» bvi_let_compile_v from_bvlProg_env_55 -/
def from_bvlProg_env_56 : sem_env v :=
  write (implode (lit "bvi_let_compile")) bvi_let_compile_v from_bvlProg_env_55

/- HOL4: bvi_let_compile_exp_v =
  Closure (merge_env from_bvlProg_env_56 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Mat
       (App Opapp
          [App Opapp [App Opapp [Var (Short «bvi_let_compile»); Con (SOME (Short «[]»)) []]; Lit (IntLit 0)];
           Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def bvi_let_compile_exp_v : v :=
  Closure (merge_env from_bvlProg_env_56 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Mat
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bvi_let_compile"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []],
              Lit (IntLit (int_of_num 0))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
            [Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_bvlProg_env_57 = write «bvi_let_compile_exp» bvi_let_compile_exp_v from_bvlProg_env_56 -/
def from_bvlProg_env_57 : sem_env v :=
  write (implode (lit "bvi_let_compile_exp")) bvi_let_compile_exp_v from_bvlProg_env_56

/- HOL4: bvi_tailrec_is_rec_v =
  Closure (merge_env from_bvlProg_env_57 (merge_env from_bviProg_env_21 init_env)) «v20»
    (Fun «v19»
       (Mat (Var (Short «v19»))
          [(Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
              [Pvar «v14»; Pvar «v12»; Pvar «v11»; Pcon (SOME (Short «None»)) []],
            App Equality [Var (Short «v12»); Con (SOME (Short «Some»)) [Var (Short «v20»)]]);
           (Pvar «v18»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def bvi_tailrec_is_rec_v : v :=
  Closure (merge_env from_bvlProg_env_57 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v19"))
      (Mat (Ident («namespace».Short (implode (lit "v19"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pcon (some («namespace».Short (implode (lit "None")))) []],
            App Equality
              [Ident («namespace».Short (implode (lit "v12"))),
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Ident («namespace».Short (implode (lit "v20")))]]),
          (Pvar (implode (lit "v18")),
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_bvlProg_env_58 = write «bvi_tailrec_is_rec» bvi_tailrec_is_rec_v from_bvlProg_env_57 -/
def from_bvlProg_env_58 : sem_env v :=
  write (implode (lit "bvi_tailrec_is_rec")) bvi_tailrec_is_rec_v from_bvlProg_env_57

/- HOL4: backend_common_small_enough_int_v =
  Closure (merge_env from_bvlProg_env_58 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-268435457)); Var (Short «v1»)])
       (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 268435457)])) -/
def backend_common_small_enough_int_v : v :=
  Closure (merge_env from_bvlProg_env_58 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Log Andalso
      (App (Test (Compare Leq) IntT)
        [Lit (IntLit (-int_of_num 268435457)), Ident («namespace».Short (implode (lit "v1")))])
      (App (Test (Compare Leq) IntT)
        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 268435457))]))

/- HOL4: from_bvlProg_env_59 =
  write «backend_common_small_enough_int» backend_common_small_enough_int_v from_bvlProg_env_58 -/
def from_bvlProg_env_59 : sem_env v :=
  write (implode (lit "backend_common_small_enough_int")) backend_common_small_enough_int_v from_bvlProg_env_58

/- HOL4: bvi_tailrec_is_const_v =
  Closure (merge_env from_bvlProg_env_59 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v3»]],
         App Opapp [Var (Short «backend_common_small_enough_int»); Var (Short «v3»)]);
        (Pvar «v6»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def bvi_tailrec_is_const_v : v :=
  Closure (merge_env from_bvlProg_env_59 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Pvar (implode (lit "v3"))]],
          App Opapp
            [Ident («namespace».Short (implode (lit "backend_common_small_enough_int"))),
              Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")),
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_bvlProg_env_60 = write «bvi_tailrec_is_const» bvi_tailrec_is_const_v from_bvlProg_env_59 -/
def from_bvlProg_env_60 : sem_env v :=
  write (implode (lit "bvi_tailrec_is_const")) bvi_tailrec_is_const_v from_bvlProg_env_59

/- HOL4: from_bvlProg_env_61 =
  write_cons «Noop» (0,TypeStamp «Noop» 153 3)
    (write_cons «Append_1» (0,TypeStamp «Append_1» 153 2)
       (write_cons «Times» (0,TypeStamp «Times» 153 1)
          (write_cons «Plus» (0,TypeStamp «Plus» 153 0) from_bvlProg_env_60))) -/
def from_bvlProg_env_61 : sem_env v :=
  write_cons (implode (lit "Noop")) (0, TypeStamp (implode (lit "Noop")) 153 3)
    (write_cons (implode (lit "Append_1")) (0, TypeStamp (implode (lit "Append_1")) 153 2)
      (write_cons (implode (lit "Times")) (0, TypeStamp (implode (lit "Times")) 153 1)
        (write_cons (implode (lit "Plus")) (0, TypeStamp (implode (lit "Plus")) 153 0) from_bvlProg_env_60)))

/- HOL4: bvi_tailrec_from_op_v =
  Closure (merge_env from_bvlProg_env_61 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Add_2»))) []],
         Con (SOME (Short «Plus»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mult»))) []],
         Con (SOME (Short «Times»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Listappend»))) []],
         Con (SOME (Short «Append_1»)) []); (Pvar «v12»,Con (SOME (Short «Noop»)) [])]) -/
def bvi_tailrec_from_op_v : v :=
  Closure (merge_env from_bvlProg_env_61 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Plus")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []],
          Con (some («namespace».Short (implode (lit "Times")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                []],
          Con (some («namespace».Short (implode (lit "Append_1")))) []),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "Noop")))) [])])

/- HOL4: from_bvlProg_env_62 = write «bvi_tailrec_from_op» bvi_tailrec_from_op_v from_bvlProg_env_61 -/
def from_bvlProg_env_62 : sem_env v :=
  write (implode (lit "bvi_tailrec_from_op")) bvi_tailrec_from_op_v from_bvlProg_env_61

/- HOL4: bvi_tailrec_op_eq_v =
  Closure (merge_env from_bvlProg_env_62 (merge_env from_bviProg_env_21 init_env)) «v25»
    (Fun «v26»
       (Mat (Var (Short «v26»))
          [(Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v20»; Pvar «v19»],
            Mat (Var (Short «v25»))
              [(Pcon (SOME (Short «Plus»)) [],
                App Equality
                  [Var (Short «v20»);
                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                     [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]]);
               (Pcon (SOME (Short «Times»)) [],
                App Equality
                  [Var (Short «v20»);
                   Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Mult»))) []]]);
               (Pcon (SOME (Short «Append_1»)) [],
                App Equality
                  [Var (Short «v20»);
                   Con (SOME (Long «explorerProg» (Short «Blockop»)))
                     [Con (SOME (Long «explorerProg» (Short «Listappend»))) []]]);
               (Pvar «v18»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pvar «v24»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def bvi_tailrec_op_eq_v : v :=
  Closure (merge_env from_bvlProg_env_62 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v25"))
    (Fun (implode (lit "v26"))
      (Mat (Ident («namespace».Short (implode (lit "v26"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
            Mat (Ident («namespace».Short (implode (lit "v25"))))
              [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
                  App Equality
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Add_2")))))
                            []]]),
                (Pcon (some («namespace».Short (implode (lit "Times")))) [],
                  App Equality
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Mult")))))
                            []]]),
                (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
                  App Equality
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Listappend")))))
                            []]]),
                (Pvar (implode (lit "v18")),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pvar (implode (lit "v24")),
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_bvlProg_env_63 = write «bvi_tailrec_op_eq» bvi_tailrec_op_eq_v from_bvlProg_env_62 -/
def from_bvlProg_env_63 : sem_env v :=
  write (implode (lit "bvi_tailrec_op_eq")) bvi_tailrec_op_eq_v from_bvlProg_env_62

/- HOL4: bvi_tailrec_index_of_v =
  Closure (merge_env from_bvlProg_env_63 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v3»],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
        (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def bvi_tailrec_index_of_v : v :=
  Closure (merge_env from_bvlProg_env_63 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_64 = write «bvi_tailrec_index_of» bvi_tailrec_index_of_v from_bvlProg_env_63 -/
def from_bvlProg_env_64 : sem_env v :=
  write (implode (lit "bvi_tailrec_index_of")) bvi_tailrec_index_of_v from_bvlProg_env_63

/- HOL4: bvi_tailrec_args_from_v =
  Closure (merge_env from_bvlProg_env_64 (merge_env from_bviProg_env_21 init_env)) «v25»
    (Mat (Var (Short «v25»))
       [(Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
           [Pvar «v20»; Pcon (SOME (Short «Some»)) [Pvar «v18»]; Pvar «v16»; Pvar «v15»],
         Con (SOME (Short «Some»))
           [Con NONE [Var (Short «v20»); Con NONE [Var (Short «v18»); Con NONE [Var (Short «v16»); Var (Short «v15»)]]]]);
        (Pvar «v24»,Con (SOME (Short «None»)) [])]) -/
def bvi_tailrec_args_from_v : v :=
  Closure (merge_env from_bvlProg_env_64 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v25"))
    (Mat (Ident («namespace».Short (implode (lit "v25"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
            [Pvar (implode (lit "v20")),
              Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v18"))],
              Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v20"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v18"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v16"))),
                          Ident («namespace».Short (implode (lit "v15")))]]]]),
        (Pvar (implode (lit "v24")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_65 = write «bvi_tailrec_args_from» bvi_tailrec_args_from_v from_bvlProg_env_64 -/
def from_bvlProg_env_65 : sem_env v :=
  write (implode (lit "bvi_tailrec_args_from")) bvi_tailrec_args_from_v from_bvlProg_env_64

/- HOL4: bvi_tailrec_get_bin_args_v =
  Closure (merge_env from_bvlProg_env_65 (merge_env from_bviProg_env_21 init_env)) «v19»
    (Mat (Var (Short «v19»))
       [(Pcon (SOME (Long «explorerProg» (Short «Op_1»)))
           [Pvar «v14»;
            Pcon (SOME (Short «::»)) [Pvar «v12»; Pcon (SOME (Short «::»)) [Pvar «v11»; Pcon (SOME (Short «[]»)) []]]],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v12»); Var (Short «v11»)]]);
        (Pvar «v18»,Con (SOME (Short «None»)) [])]) -/
def bvi_tailrec_get_bin_args_v : v :=
  Closure (merge_env from_bvlProg_env_65 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v19"))
    (Mat (Ident («namespace».Short (implode (lit "v19"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Pvar (implode (lit "v14")),
              Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v12")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pcon (some («namespace».Short (implode (lit "[]")))) []]]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]]),
        (Pvar (implode (lit "v18")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_66 = write «bvi_tailrec_get_bin_args» bvi_tailrec_get_bin_args_v from_bvlProg_env_65 -/
def from_bvlProg_env_66 : sem_env v :=
  write (implode (lit "bvi_tailrec_get_bin_args")) bvi_tailrec_get_bin_args_v from_bvlProg_env_65

/- HOL4: bvi_tailrec_is_arith_v =
  Closure (merge_env from_bvlProg_env_66 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Add_2»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mult»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def bvi_tailrec_is_arith_v : v :=
  Closure (merge_env from_bvlProg_env_66 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v12")),
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_bvlProg_env_67 = write «bvi_tailrec_is_arith» bvi_tailrec_is_arith_v from_bvlProg_env_66 -/
def from_bvlProg_env_67 : sem_env v :=
  write (implode (lit "bvi_tailrec_is_arith")) bvi_tailrec_is_arith_v from_bvlProg_env_66

/- HOL4: bvi_tailrec_is_rel_v =
  Closure (merge_env from_bvlProg_env_67 (merge_env from_bviProg_env_21 init_env)) «v16»
    (Mat (Var (Short «v16»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Less_2»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Lesseq»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Greater_1»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Greatereq»))) []],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v15»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def bvi_tailrec_is_rel_v : v :=
  Closure (merge_env from_bvlProg_env_67 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v16"))
    (Mat (Ident («namespace».Short (implode (lit "v16"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greater_1")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                []],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v15")),
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_bvlProg_env_68 = write «bvi_tailrec_is_rel» bvi_tailrec_is_rel_v from_bvlProg_env_67 -/
def from_bvlProg_env_68 : sem_env v :=
  write (implode (lit "bvi_tailrec_is_rel")) bvi_tailrec_is_rel_v from_bvlProg_env_67

/- HOL4: from_bvlProg_env_69 =
  write_cons «Any» (0,TypeStamp «Any» 154 2)
    (write_cons «List_1» (0,TypeStamp «List_1» 154 1)
       (write_cons «Int» (0,TypeStamp «Int» 154 0) from_bvlProg_env_68)) -/
def from_bvlProg_env_69 : sem_env v :=
  write_cons (implode (lit "Any")) (0, TypeStamp (implode (lit "Any")) 154 2)
    (write_cons (implode (lit "List_1")) (0, TypeStamp (implode (lit "List_1")) 154 1)
      (write_cons (implode (lit "Int")) (0, TypeStamp (implode (lit "Int")) 154 0) from_bvlProg_env_68))

/- HOL4: bvi_tailrec_decide_ty_v =
  Closure (merge_env from_bvlProg_env_69 (merge_env from_bviProg_env_21 init_env)) «v10»
    (Fun «v11»
       (Mat (Con NONE [Var (Short «v10»); Var (Short «v11»)])
          [(Pcon NONE [Pcon (SOME (Short «Int»)) []; Pcon (SOME (Short «Int»)) []],Con (SOME (Short «Int»)) []);
           (Pcon NONE [Pcon (SOME (Short «List_1»)) []; Pcon (SOME (Short «List_1»)) []],Con (SOME (Short «List_1»)) []);
           (Pvar «v9»,Con (SOME (Short «Any»)) [])])) -/
def bvi_tailrec_decide_ty_v : v :=
  Closure (merge_env from_bvlProg_env_69 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Con none [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v11")))])
        [(Pcon none
              [Pcon (some («namespace».Short (implode (lit "Int")))) [],
                Pcon (some («namespace».Short (implode (lit "Int")))) []],
            Con (some («namespace».Short (implode (lit "Int")))) []),
          (Pcon none
              [Pcon (some («namespace».Short (implode (lit "List_1")))) [],
                Pcon (some («namespace».Short (implode (lit "List_1")))) []],
            Con (some («namespace».Short (implode (lit "List_1")))) []),
          (Pvar (implode (lit "v9")), Con (some («namespace».Short (implode (lit "Any")))) [])]))

/- HOL4: from_bvlProg_env_70 = write «bvi_tailrec_decide_ty» bvi_tailrec_decide_ty_v from_bvlProg_env_69 -/
def from_bvlProg_env_70 : sem_env v :=
  write (implode (lit "bvi_tailrec_decide_ty")) bvi_tailrec_decide_ty_v from_bvlProg_env_69

/- HOL4: bvi_tailrec_arg_ty_v =
  Closure (merge_env from_bvlProg_env_70 (merge_env from_bviProg_env_21 init_env)) «v37»
    (Mat (Var (Short «v37»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Add_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mult»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Div_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mod»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Lesseq»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Less_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Greater_1»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Greatereq»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v30»]],
         If (App Opapp [Var (Short «backend_common_small_enough_int»); Var (Short «v30»)]) (Con (SOME (Short «Int»)) [])
           (Con (SOME (Short «Any»)) []));
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Listappend»))) []],
         Con (SOME (Short «List_1»)) []); (Pvar «v36»,Con (SOME (Short «Any»)) [])]) -/
def bvi_tailrec_arg_ty_v : v :=
  Closure (merge_env from_bvlProg_env_70 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v37"))
    (Mat (Ident («namespace».Short (implode (lit "v37"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greater_1")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Pvar (implode (lit "v30"))]],
          If
            (App Opapp
              [Ident («namespace».Short (implode (lit "backend_common_small_enough_int"))),
                Ident («namespace».Short (implode (lit "v30")))])
            (Con (some («namespace».Short (implode (lit "Int")))) [])
            (Con (some («namespace».Short (implode (lit "Any")))) [])),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                []],
          Con (some («namespace».Short (implode (lit "List_1")))) []),
        (Pvar (implode (lit "v36")), Con (some («namespace».Short (implode (lit "Any")))) [])])

/- HOL4: from_bvlProg_env_71 = write «bvi_tailrec_arg_ty» bvi_tailrec_arg_ty_v from_bvlProg_env_70 -/
def from_bvlProg_env_71 : sem_env v :=
  write (implode (lit "bvi_tailrec_arg_ty")) bvi_tailrec_arg_ty_v from_bvlProg_env_70

/- HOL4: NUM cons_tag backend_common_cons_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_71 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 0)) (build_state (refs ++ refs') po') backend_common_cons_tag_v ∧
    (no_change_refs (Lit (IntLit 0)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_cons_tag_v : v := (HOL.Aux.specPick fun x => NUM cons_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_71 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_bvlProg_env_72 = write «backend_common_cons_tag» backend_common_cons_tag_v from_bvlProg_env_71 -/
def from_bvlProg_env_72 : sem_env v :=
  write (implode (lit "backend_common_cons_tag")) backend_common_cons_tag_v from_bvlProg_env_71

/- HOL4: NUM nil_tag backend_common_nil_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_72 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 0)) (build_state (refs ++ refs') po') backend_common_nil_tag_v ∧
    (no_change_refs (Lit (IntLit 0)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_nil_tag_v : v := (HOL.Aux.specPick fun x => NUM nil_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_72 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_bvlProg_env_73 = write «backend_common_nil_tag» backend_common_nil_tag_v from_bvlProg_env_72 -/
def from_bvlProg_env_73 : sem_env v :=
  write (implode (lit "backend_common_nil_tag")) backend_common_nil_tag_v from_bvlProg_env_72

/- HOL4: bvi_tailrec_op_ty_v =
  Closure (merge_env from_bvlProg_env_73 (merge_env from_bviProg_env_21 init_env)) «v28»
    (Mat (Var (Short «v28»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Add_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mult»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Div_2»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mod»))) []],
         Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Listappend»))) []],
         Con (SOME (Short «List_1»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v21»]],
         If
           (Log Orelse (App (Test Equal IntT) [Var (Short «v21»); Var (Short «backend_common_cons_tag»)])
              (App (Test Equal IntT) [Var (Short «v21»); Var (Short «backend_common_nil_tag»)]))
           (Con (SOME (Short «List_1»)) []) (Con (SOME (Short «Any»)) []));
        (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v24»]],
         If (App Opapp [Var (Short «backend_common_small_enough_int»); Var (Short «v24»)]) (Con (SOME (Short «Int»)) [])
           (Con (SOME (Short «Any»)) [])); (Pvar «v27»,Con (SOME (Short «Any»)) [])]) -/
def bvi_tailrec_op_ty_v : v :=
  Closure (merge_env from_bvlProg_env_73 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v28"))
    (Mat (Ident («namespace».Short (implode (lit "v28"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                []],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                []],
          Con (some («namespace».Short (implode (lit "List_1")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                [Pvar (implode (lit "v21"))]],
          If
            (Log Orelse
              (App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v21"))),
                  Ident («namespace».Short (implode (lit "backend_common_cons_tag")))])
              (App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v21"))),
                  Ident («namespace».Short (implode (lit "backend_common_nil_tag")))]))
            (Con (some («namespace».Short (implode (lit "List_1")))) [])
            (Con (some («namespace».Short (implode (lit "Any")))) [])),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Pvar (implode (lit "v24"))]],
          If
            (App Opapp
              [Ident («namespace».Short (implode (lit "backend_common_small_enough_int"))),
                Ident («namespace».Short (implode (lit "v24")))])
            (Con (some («namespace».Short (implode (lit "Int")))) [])
            (Con (some («namespace».Short (implode (lit "Any")))) [])),
        (Pvar (implode (lit "v27")), Con (some («namespace».Short (implode (lit "Any")))) [])])

/- HOL4: from_bvlProg_env_74 = write «bvi_tailrec_op_ty» bvi_tailrec_op_ty_v from_bvlProg_env_73 -/
def from_bvlProg_env_74 : sem_env v :=
  write (implode (lit "bvi_tailrec_op_ty")) bvi_tailrec_op_ty_v from_bvlProg_env_73

/- HOL4: bvi_tailrec_op_type_v =
  Closure (merge_env from_bvlProg_env_74 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Plus»)) [],Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Short «Times»)) [],Con (SOME (Short «Int»)) []);
        (Pcon (SOME (Short «Append_1»)) [],Con (SOME (Short «List_1»)) []);
        (Pcon (SOME (Short «Noop»)) [],Con (SOME (Short «Any»)) [])]) -/
def bvi_tailrec_op_type_v : v :=
  Closure (merge_env from_bvlProg_env_74 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Short (implode (lit "Times")))) [],
          Con (some («namespace».Short (implode (lit "Int")))) []),
        (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
          Con (some («namespace».Short (implode (lit "List_1")))) []),
        (Pcon (some («namespace».Short (implode (lit "Noop")))) [],
          Con (some («namespace».Short (implode (lit "Any")))) [])])

/- HOL4: from_bvlProg_env_75 = write «bvi_tailrec_op_type» bvi_tailrec_op_type_v from_bvlProg_env_74 -/
def from_bvlProg_env_75 : sem_env v :=
  write (implode (lit "bvi_tailrec_op_type")) bvi_tailrec_op_type_v from_bvlProg_env_74

/- HOL4: list_map2_2_v =
  Recclosure (merge_env from_bvlProg_env_75 (merge_env from_bviProg_env_21 init_env))
    [(«list_map2_2»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «::»))
                      [App Opapp [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v2»)];
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «list_map2_2»); Var (Short «v5»)]; Var (Short «v3»)];
                          Var (Short «v1»)]])])])))] «list_map2_2» -/
def list_map2_2_v : v :=
  Recclosure (merge_env from_bvlProg_env_75 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "list_map2_2"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "list_map2_2"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v1")))]])])])))]
    (implode (lit "list_map2_2"))

/- HOL4: from_bvlProg_env_76 = write «list_map2_2» list_map2_2_v from_bvlProg_env_75 -/
def from_bvlProg_env_76 : sem_env v := write (implode (lit "list_map2_2")) list_map2_2_v from_bvlProg_env_75

/- HOL4: bvi_tailrec_last1_v =
  Recclosure (merge_env from_bvlProg_env_76 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_last1»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v4»)]);
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              App Opapp [Var (Short «bvi_tailrec_last1»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])]
    «bvi_tailrec_last1» -/
def bvi_tailrec_last1_v : v :=
  Recclosure (merge_env from_bvlProg_env_76 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_last1"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_last1"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]])])])]
    (implode (lit "bvi_tailrec_last1"))

/- HOL4: from_bvlProg_env_77 = write «bvi_tailrec_last1» bvi_tailrec_last1_v from_bvlProg_env_76 -/
def from_bvlProg_env_77 : sem_env v :=
  write (implode (lit "bvi_tailrec_last1")) bvi_tailrec_last1_v from_bvlProg_env_76

/- HOL4: bvi_tailrec_opbinargs_v =
  Closure (merge_env from_bvlProg_env_77 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (If
          (App (Arith Not BoolT)
             [App Opapp [App Opapp [Var (Short «bvi_tailrec_op_eq»); Var (Short «v2»)]; Var (Short «v1»)]])
          (Con (SOME (Short «None»)) []) (App Opapp [Var (Short «bvi_tailrec_get_bin_args»); Var (Short «v1»)]))) -/
def bvi_tailrec_opbinargs_v : v :=
  Closure (merge_env from_bvlProg_env_77 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (App (Arith ast.Not BoolT)
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bvi_tailrec_op_eq"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))]])
        (Con (some («namespace».Short (implode (lit "None")))) [])
        (App Opapp
          [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
            Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: from_bvlProg_env_78 = write «bvi_tailrec_opbinargs» bvi_tailrec_opbinargs_v from_bvlProg_env_77 -/
def from_bvlProg_env_78 : sem_env v :=
  write (implode (lit "bvi_tailrec_opbinargs")) bvi_tailrec_opbinargs_v from_bvlProg_env_77

/- HOL4: bvi_tailrec_to_op_v =
  Closure (merge_env from_bvlProg_env_78 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Plus»)) [],
         Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]);
        (Pcon (SOME (Short «Times»)) [],
         Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Mult»))) []]);
        (Pcon (SOME (Short «Append_1»)) [],
         Con (SOME (Long «explorerProg» (Short «Blockop»))) [Con (SOME (Long «explorerProg» (Short «Listappend»))) []]);
        (Pcon (SOME (Short «Noop»)) [],
         Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Mod»))) []])]) -/
def bvi_tailrec_to_op_v : v :=
  Closure (merge_env from_bvlProg_env_78 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []]),
        (Pcon (some («namespace».Short (implode (lit "Times")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []]),
        (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                []]),
        (Pcon (some («namespace».Short (implode (lit "Noop")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                []])])

/- HOL4: from_bvlProg_env_79 = write «bvi_tailrec_to_op» bvi_tailrec_to_op_v from_bvlProg_env_78 -/
def from_bvlProg_env_79 : sem_env v :=
  write (implode (lit "bvi_tailrec_to_op")) bvi_tailrec_to_op_v from_bvlProg_env_78

/- HOL4: bvi_tailrec_apply_op_v =
  Closure (merge_env from_bvlProg_env_79 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Long «explorerProg» (Short «Op_1»)))
             [App Opapp [Var (Short «bvi_tailrec_to_op»); Var (Short «v3»)];
              Con (SOME (Short «::»))
                [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]))) -/
def bvi_tailrec_apply_op_v : v :=
  Closure (merge_env from_bvlProg_env_79 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
          [App Opapp
              [Ident («namespace».Short (implode (lit "bvi_tailrec_to_op"))),
                Ident («namespace».Short (implode (lit "v3")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])))

/- HOL4: from_bvlProg_env_80 = write «bvi_tailrec_apply_op» bvi_tailrec_apply_op_v from_bvlProg_env_79 -/
def from_bvlProg_env_80 : sem_env v :=
  write (implode (lit "bvi_tailrec_apply_op")) bvi_tailrec_apply_op_v from_bvlProg_env_79

/- HOL4: bvi_tailrec_try_swap_v =
  Closure (merge_env from_bvlProg_env_80 (merge_env from_bviProg_env_21 init_env)) «v10»
    (Fun «v11»
       (Fun «v12»
          (Mat (Var (Short «v11»))
             [(Pcon (SOME (Short «Plus»)) [],
               Mat
                 (App Opapp
                    [App Opapp [Var (Short «bvi_tailrec_opbinargs»); Con (SOME (Short «Plus»)) []]; Var (Short «v12»)])
                 [(Pcon (SOME (Short «None»)) [],Var (Short «v12»));
                  (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                   Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       If
                         (App Opapp [App Opapp [Var (Short «bvi_tailrec_is_rec»); Var (Short «v10»)]; Var (Short «v2»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvi_tailrec_apply_op»); Con (SOME (Short «Plus»)) []];
                                Var (Short «v1»)]; Var (Short «v2»)]) (Var (Short «v12»)))])]);
              (Pcon (SOME (Short «Times»)) [],
               Mat
                 (App Opapp
                    [App Opapp [Var (Short «bvi_tailrec_opbinargs»); Con (SOME (Short «Times»)) []]; Var (Short «v12»)])
                 [(Pcon (SOME (Short «None»)) [],Var (Short «v12»));
                  (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                   Mat (Var (Short «v6»))
                     [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                       If
                         (App Opapp [App Opapp [Var (Short «bvi_tailrec_is_rec»); Var (Short «v10»)]; Var (Short «v5»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvi_tailrec_apply_op»); Con (SOME (Short «Times»)) []];
                                Var (Short «v4»)]; Var (Short «v5»)]) (Var (Short «v12»)))])]);
              (Pcon (SOME (Short «Append_1»)) [],Var (Short «v12»));
              (Pcon (SOME (Short «Noop»)) [],
               Mat
                 (App Opapp
                    [App Opapp [Var (Short «bvi_tailrec_opbinargs»); Con (SOME (Short «Noop»)) []]; Var (Short «v12»)])
                 [(Pcon (SOME (Short «None»)) [],Var (Short «v12»));
                  (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                   Mat (Var (Short «v9»))
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       If
                         (App Opapp [App Opapp [Var (Short «bvi_tailrec_is_rec»); Var (Short «v10»)]; Var (Short «v8»)])
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvi_tailrec_apply_op»); Con (SOME (Short «Noop»)) []];
                                Var (Short «v7»)]; Var (Short «v8»)]) (Var (Short «v12»)))])])]))) -/
def bvi_tailrec_try_swap_v : v :=
  Closure (merge_env from_bvlProg_env_80 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v12"))
        (Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
              Mat
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_opbinargs"))),
                        Con (some («namespace».Short (implode (lit "Plus")))) []],
                    Ident («namespace».Short (implode (lit "v12")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Ident («namespace».Short (implode (lit "v12")))),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                        Con (some («namespace».Short (implode (lit "Plus")))) []],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Ident («namespace».Short (implode (lit "v12")))))])]),
            (Pcon (some («namespace».Short (implode (lit "Times")))) [],
              Mat
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_opbinargs"))),
                        Con (some («namespace».Short (implode (lit "Times")))) []],
                    Ident («namespace».Short (implode (lit "v12")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Ident («namespace».Short (implode (lit "v12")))),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v5")))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                        Con (some («namespace».Short (implode (lit "Times")))) []],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v5")))])
                            (Ident («namespace».Short (implode (lit "v12")))))])]),
            (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
              Ident («namespace».Short (implode (lit "v12")))),
            (Pcon (some («namespace».Short (implode (lit "Noop")))) [],
              Mat
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_opbinargs"))),
                        Con (some («namespace».Short (implode (lit "Noop")))) []],
                    Ident («namespace».Short (implode (lit "v12")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Ident («namespace».Short (implode (lit "v12")))),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v8")))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                        Con (some («namespace».Short (implode (lit "Noop")))) []],
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v8")))])
                            (Ident («namespace».Short (implode (lit "v12")))))])])])))

/- HOL4: from_bvlProg_env_81 = write «bvi_tailrec_try_swap» bvi_tailrec_try_swap_v from_bvlProg_env_80 -/
def from_bvlProg_env_81 : sem_env v :=
  write (implode (lit "bvi_tailrec_try_swap")) bvi_tailrec_try_swap_v from_bvlProg_env_80

/- HOL4: bvi_tailrec_term_ok_int_v =
  Recclosure (merge_env from_bvlProg_env_81 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_term_ok_int»,«v27»,
      Fun «v26»
        (Mat (Var (Short «v26»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
             If
               (App (Test (Compare Lt) IntT)
                  [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v27»)]])
               (App Equality
                  [App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v1»)]; Var (Short «v27»)];
                   Con (SOME (Short «Int»)) []]) (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]));
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v19»; Pvar «v18»],
             Mat (App Opapp [Var (Short «bvi_tailrec_get_bin_args»); Var (Short «v26»)])
               [(Pcon (SOME (Short «None»)) [],
                 Log Andalso (App Equality [Var (Short «v18»); Con (SOME (Short «[]»)) []])
                   (App Opapp [Var (Short «bvi_tailrec_is_const»); Var (Short «v19»)]));
                (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                 Mat (Var (Short «v17»))
                   [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                     Log Andalso
                       (Log Andalso (App Opapp [Var (Short «bvi_tailrec_is_arith»); Var (Short «v19»)])
                          (App Opapp
                             [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v27»)]; Var (Short «v16»)]))
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v27»)]; Var (Short «v15»)]))])]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v25»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]))] «bvi_tailrec_term_ok_int» -/
def bvi_tailrec_term_ok_int_v : v :=
  Recclosure (merge_env from_bvlProg_env_81 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_term_ok_int"), implode (lit "v27"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v26"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v27")))]])
                  (App Equality
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "list_el"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v27")))],
                      Con (some («namespace».Short (implode (lit "Int")))) []])
                  (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v7"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v8"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                    Pvar (implode (lit "v9"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                      Ident («namespace».Short (implode (lit "v26")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Log Andalso
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v18"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tailrec_is_const"))),
                            Ident («namespace».Short (implode (lit "v19")))])),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v17"))],
                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                        [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Log Andalso
                              (Log Andalso
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_is_arith"))),
                                    Ident («namespace».Short (implode (lit "v19")))])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                        Ident («namespace».Short (implode (lit "v27")))],
                                    Ident («namespace».Short (implode (lit "v16")))]))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Ident («namespace».Short (implode (lit "v15")))]))])]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                    Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v25"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))]
    (implode (lit "bvi_tailrec_term_ok_int"))

/- HOL4: from_bvlProg_env_82 = write «bvi_tailrec_term_ok_int» bvi_tailrec_term_ok_int_v from_bvlProg_env_81 -/
def from_bvlProg_env_82 : sem_env v :=
  write (implode (lit "bvi_tailrec_term_ok_int")) bvi_tailrec_term_ok_int_v from_bvlProg_env_81

/- HOL4: bvi_tailrec_term_ok_any_v =
  Recclosure (merge_env from_bvlProg_env_82 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_term_ok_any»,«v26»,
      Fun «v27»
        (Fun «v28»
           (Mat (Var (Short «v28»))
              [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
                If (App (Arith Not BoolT) [Var (Short «v27»)])
                  (App (Test (Compare Lt) IntT)
                     [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v26»)]])
                  (If
                     (App (Test (Compare Lt) IntT)
                        [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v26»)]])
                     (App Equality
                        [App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v1»)]; Var (Short «v26»)];
                         Con (SOME (Short «List_1»)) []])
                     (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
               (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v19»; Pvar «v18»],
                Mat
                  (App Opapp
                     [Var (Short «bvi_tailrec_get_bin_args»);
                      Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v19»); Var (Short «v18»)]])
                  [(Pcon (SOME (Short «None»)) [],
                    Log Andalso (App Equality [Var (Short «v18»); Con (SOME (Short «[]»)) []])
                      (If (Var (Short «v27»))
                         (App Equality
                            [Var (Short «v19»);
                             Con (SOME (Long «explorerProg» (Short «Blockop»)))
                               [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]]])
                         (App Opapp [Var (Short «bvi_tailrec_is_const»); Var (Short «v19»)])));
                   (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                    Mat (Var (Short «v17»))
                      [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                        If
                          (App Equality
                             [Var (Short «v19»);
                              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                [Con (SOME (Long «explorerProg» (Short «Listappend»))) []]])
                          (Log Andalso
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v26»)];
                                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v16»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v26»)];
                                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v15»)]))
                          (If
                             (Log Andalso (App (Arith Not BoolT) [Var (Short «v27»)])
                                (App Opapp [Var (Short «bvi_tailrec_is_arith»); Var (Short «v19»)]))
                             (Log Andalso
                                (App Opapp
                                   [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v26»)];
                                    Var (Short «v16»)])
                                (App Opapp
                                   [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v26»)];
                                    Var (Short «v15»)]))
                             (If
                                (Log Andalso (App (Arith Not BoolT) [Var (Short «v27»)])
                                   (App Opapp [Var (Short «bvi_tailrec_is_rel»); Var (Short «v19»)]))
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v26»)];
                                       Var (Short «v16»)])
                                   (App Opapp
                                      [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v26»)];
                                       Var (Short «v15»)]))
                                (If
                                   (App Equality
                                      [Var (Short «v19»);
                                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                         [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]]])
                                   (Log Andalso
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v26»)];
                                             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                          Var (Short «v16»)])
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v26»)];
                                             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                          Var (Short «v15»)]))
                                   (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))))])]);
               (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                  [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v25»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])))] «bvi_tailrec_term_ok_any» -/
def bvi_tailrec_term_ok_any_v : v :=
  Recclosure (merge_env from_bvlProg_env_82 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_term_ok_any"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Fun (implode (lit "v28"))
            (Mat (Ident («namespace».Short (implode (lit "v28"))))
              [(Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                    [Pvar (implode (lit "v1"))],
                  If (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v27")))])
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v1"))),
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v26")))]])
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              Ident («namespace».Short (implode (lit "v26")))]])
                      (App Equality
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "list_el"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v26")))],
                          Con (some («namespace».Short (implode (lit "List_1")))) []])
                      (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                    [Pvar (implode (lit "v7"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                    [Pvar (implode (lit "v8"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                      Pvar (implode (lit "v9"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_1")))))
                          [Ident («namespace».Short (implode (lit "v19"))),
                            Ident («namespace».Short (implode (lit "v18")))]])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Log Andalso
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v18"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (If (Ident («namespace».Short (implode (lit "v27"))))
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Cons_1")))))
                                      [Lit (IntLit (int_of_num 0))]]])
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tailrec_is_const"))),
                                Ident («namespace».Short (implode (lit "v19")))]))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v17"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v19"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Listappend")))))
                                          []]])
                                (Log Andalso
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                                              Ident («namespace».Short (implode (lit "v26")))],
                                          App (Test (Compare Leq) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                      Ident («namespace».Short (implode (lit "v16")))])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                                              Ident («namespace».Short (implode (lit "v26")))],
                                          App (Test (Compare Leq) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                      Ident («namespace».Short (implode (lit "v15")))]))
                                (If
                                  (Log Andalso
                                    (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v27")))])
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_is_arith"))),
                                        Ident («namespace».Short (implode (lit "v19")))]))
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Ident («namespace».Short (implode (lit "v15")))]))
                                  (If
                                    (Log Andalso
                                      (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v27")))])
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rel"))),
                                          Ident («namespace».Short (implode (lit "v19")))]))
                                    (Log Andalso
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                              Ident («namespace».Short (implode (lit "v26")))],
                                          Ident («namespace».Short (implode (lit "v16")))])
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                                              Ident («namespace».Short (implode (lit "v26")))],
                                          Ident («namespace».Short (implode (lit "v15")))]))
                                    (If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v19"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Blockop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Cons_1")))))
                                                [Lit (IntLit (int_of_num 0))]]])
                                      (Log Andalso
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                App (Test (Compare Leq) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v16")))])
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v15")))]))
                                      (App (Test (Compare Lt) IntT)
                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))))])]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                    [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                      Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                    [Pvar (implode (lit "v25"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])))]
    (implode (lit "bvi_tailrec_term_ok_any"))

/- HOL4: from_bvlProg_env_83 = write «bvi_tailrec_term_ok_any» bvi_tailrec_term_ok_any_v from_bvlProg_env_82 -/
def from_bvlProg_env_83 : sem_env v :=
  write (implode (lit "bvi_tailrec_term_ok_any")) bvi_tailrec_term_ok_any_v from_bvlProg_env_82

/- HOL4: bvi_tailrec_term_ok_v =
  Closure (merge_env from_bvlProg_env_83 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (Mat (Var (Short «v3»))
             [(Pcon (SOME (Short «Int»)) [],
               App Opapp [App Opapp [Var (Short «bvi_tailrec_term_ok_int»); Var (Short «v2»)]; Var (Short «v1»)]);
              (Pcon (SOME (Short «List_1»)) [],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v2»)];
                     App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v1»)]);
              (Pcon (SOME (Short «Any»)) [],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «bvi_tailrec_term_ok_any»); Var (Short «v2»)];
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v1»)])]))) -/
def bvi_tailrec_term_ok_v : v :=
  Closure (merge_env from_bvlProg_env_83 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "Int")))) [],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_int"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "List_1")))) [],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                  Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Any")))) [],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok_any"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                  Ident («namespace».Short (implode (lit "v1")))])])))

/- HOL4: from_bvlProg_env_84 = write «bvi_tailrec_term_ok» bvi_tailrec_term_ok_v from_bvlProg_env_83 -/
def from_bvlProg_env_84 : sem_env v :=
  write (implode (lit "bvi_tailrec_term_ok")) bvi_tailrec_term_ok_v from_bvlProg_env_83

/- HOL4: bvi_tailrec_check_op_v =
  Closure (merge_env from_bvlProg_env_84 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Fun «v6»
       (Fun «v5»
          (Fun «v4»
             (Mat
                (App Opapp
                   [App Opapp [Var (Short «bvi_tailrec_opbinargs»); Var (Short «v6»)];
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «bvi_tailrec_try_swap»); Var (Short «v5»)]; Var (Short «v6»)];
                       Var (Short «v4»)]])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                  Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      If
                        (Log Andalso
                           (App Opapp [App Opapp [Var (Short «bvi_tailrec_is_rec»); Var (Short «v5»)]; Var (Short «v1»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tailrec_term_ok»); Var (Short «v7»)];
                                  App Opapp [Var (Short «bvi_tailrec_op_type»); Var (Short «v6»)]]; Var (Short «v2»)]))
                        (Con (SOME (Short «Some»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tailrec_apply_op»); Var (Short «v6»)]; Var (Short «v2»)];
                               Var (Short «v1»)]]) (Con (SOME (Short «None»)) []))])])))) -/
def bvi_tailrec_check_op_v : v :=
  Closure (merge_env from_bvlProg_env_84 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bvi_tailrec_opbinargs"))),
                    Ident («namespace».Short (implode (lit "v6")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tailrec_try_swap"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    Ident («namespace».Short (implode (lit "v4")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      If
                        (Log Andalso
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rec"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v1")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_op_type"))),
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Ident («namespace».Short (implode (lit "v2")))]))
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))]])
                        (Con (some («namespace».Short (implode (lit "None")))) []))])]))))

/- HOL4: from_bvlProg_env_85 = write «bvi_tailrec_check_op» bvi_tailrec_check_op_v from_bvlProg_env_84 -/
def from_bvlProg_env_85 : sem_env v :=
  write (implode (lit "bvi_tailrec_check_op")) bvi_tailrec_check_op_v from_bvlProg_env_84

/- HOL4: bvi_tailrec_try_update_v =
  Closure (merge_env from_bvlProg_env_85 (merge_env from_bviProg_env_21 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat (Var (Short «v2»))
             [(Pcon (SOME (Short «None»)) [],Var (Short «v3»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               If
                 (App (Test (Compare Lt) IntT)
                    [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]])
                 (If
                    (App Equality
                       [App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v1»)]; Var (Short «v3»)];
                        Con (SOME (Short «Any»)) []])
                    (App ListAppend
                       [App ListAppend
                          [App Opapp [App Opapp [Var (Short «list_take»); Var (Short «v1»)]; Var (Short «v3»)];
                           Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
                        App Opapp
                          [App Opapp [Var (Short «list_drop»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                           Var (Short «v3»)]]) (Var (Short «v3»))) (Var (Short «v3»)))]))) -/
def bvi_tailrec_try_update_v : v :=
  Closure (merge_env from_bvlProg_env_85 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v2"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v3")))),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))),
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v3")))]])
                (If
                  (App Equality
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "list_el"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      Con (some («namespace».Short (implode (lit "Any")))) []])
                  (App ListAppend
                    [App ListAppend
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "list_take"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "list_drop"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                          Ident («namespace».Short (implode (lit "v3")))]])
                  (Ident («namespace».Short (implode (lit "v3")))))
                (Ident («namespace».Short (implode (lit "v3")))))])))

/- HOL4: from_bvlProg_env_86 = write «bvi_tailrec_try_update» bvi_tailrec_try_update_v from_bvlProg_env_85 -/
def from_bvlProg_env_86 : sem_env v :=
  write (implode (lit "bvi_tailrec_try_update")) bvi_tailrec_try_update_v from_bvlProg_env_85

/- HOL4: bvi_tailrec_update_context_v =
  Closure (merge_env from_bvlProg_env_86 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «bvi_tailrec_try_update»); Var (Short «v2»)];
                    App Opapp [Var (Short «bvi_tailrec_index_of»); Var (Short «v4»)]];
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «bvi_tailrec_try_update»); Var (Short «v2»)];
                       App Opapp [Var (Short «bvi_tailrec_index_of»); Var (Short «v3»)]]; Var (Short «v1»)]])))) -/
def bvi_tailrec_update_context_v : v :=
  Closure (merge_env from_bvlProg_env_86 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_tailrec_try_update"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_tailrec_index_of"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tailrec_try_update"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tailrec_index_of"))),
                          Ident («namespace».Short (implode (lit "v3")))]],
                  Ident («namespace».Short (implode (lit "v1")))]]))))

/- HOL4: from_bvlProg_env_87 = write «bvi_tailrec_update_context» bvi_tailrec_update_context_v from_bvlProg_env_86 -/
def from_bvlProg_env_87 : sem_env v :=
  write (implode (lit "bvi_tailrec_update_context")) bvi_tailrec_update_context_v from_bvlProg_env_86

/- HOL4: bvi_tailrec_scan_expr_v =
  Recclosure (merge_env from_bvlProg_env_87 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_scan_expr»,«v86»,
      Fun «v87»
        (Fun «v88»
           (Mat (Var (Short «v88»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v85»; Pvar «v84»],
                Mat (Var (Short «v84»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v85»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v2»],
                        Let (SOME «v1»)
                          (If
                             (App (Test (Compare Lt) IntT)
                                [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v86»)]])
                             (App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v2»)]; Var (Short «v86»)])
                             (Con (SOME (Short «Any»)) []))
                          (Con (SOME (Short «::»))
                             [Con NONE
                                [Var (Short «v86»);
                                 Con NONE
                                   [Var (Short «v1»);
                                    Con NONE
                                      [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                       Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]));
                       (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
                        Let (SOME «v27»)
                          (App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v86»)];
                                    Var (Short «v87»)];
                                 Con (SOME (Short «::»)) [Var (Short «v30»); Con (SOME (Short «[]»)) []]]])
                          (Mat (Var (Short «v27»))
                             [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                               Mat (Var (Short «v25»))
                                 [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                   Mat (Var (Short «v23»))
                                     [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                       Let (SOME «v20»)
                                         (App Opapp
                                            [Var (Long «List» (Short «hd»));
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v26»)];
                                                   Var (Short «v87»)];
                                                Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]]])
                                         (Mat (Var (Short «v20»))
                                            [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                              Mat (Var (Short «v18»))
                                                [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                  Mat (Var (Short «v16»))
                                                    [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                                      Let (SOME «v13»)
                                                        (App Opapp
                                                           [Var (Long «List» (Short «hd»));
                                                            App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «bvi_tailrec_scan_expr»);
                                                                     Var (Short «v26»)]; Var (Short «v87»)];
                                                               Con (SOME (Short «::»))
                                                                 [Var (Short «v28»); Con (SOME (Short «[]»)) []]]])
                                                        (Mat (Var (Short «v13»))
                                                           [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                                             Mat (Var (Short «v11»))
                                                               [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                                 Mat (Var (Short «v9»))
                                                                   [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                                     Let (SOME «v5»)
                                                                       (Mat (Var (Short «v14»))
                                                                          [(Pcon (SOME (Short «None»)) [],
                                                                            Var (Short «v7»));
                                                                           (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                                                            Var (Short «v14»))])
                                                                       (Let (SOME «v3»)
                                                                          (Mat (Var (Short «v5»))
                                                                             [(Pcon (SOME (Short «None»)) [],
                                                                               App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «bvi_tailrec_decide_ty»);
                                                                                     Var (Short «v17»)];
                                                                                  Var (Short «v10»)]);
                                                                              (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                                                               App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «bvi_tailrec_decide_ty»);
                                                                                     Var (Short «v17»)];
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                       [Var
                                                                                          (Short «bvi_tailrec_decide_ty»);
                                                                                        Var (Short «v10»)];
                                                                                     App Opapp
                                                                                       [Var
                                                                                          (Short «bvi_tailrec_op_type»);
                                                                                        Var (Short «v4»)]]])])
                                                                          (Con (SOME (Short «::»))
                                                                             [Con NONE
                                                                                [App Opapp
                                                                                   [App Opapp
                                                                                      [App Opapp
                                                                                         [Var (Short «list_map2_2»);
                                                                                          Var
                                                                                            (Short
                                                                                               «bvi_tailrec_decide_ty»)];
                                                                                       Var (Short «v19»)];
                                                                                    Var (Short «v12»)];
                                                                                 Con NONE
                                                                                   [Var (Short «v3»);
                                                                                    Con NONE
                                                                                      [App Opapp
                                                                                         [Var
                                                                                            (Long «Option»
                                                                                               (Short «isSome»));
                                                                                          Var (Short «v7»)];
                                                                                       Var (Short «v5»)]]];
                                                                              Con (SOME (Short «[]»)) []])))])])]))])])]))])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v43»; Pvar «v42»],
                        Let (SOME «v41»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v86»)]; Var (Short «v87»)];
                              Var (Short «v43»)])
                          (Let (SOME «v40»)
                             (App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    App Opapp [App Opapp [Var (Short «o»); Var (Short «fst»)]; Var (Short «snd»)]];
                                 Var (Short «v41»)])
                             (Let (SOME «v38»)
                                (Mat (App Opapp [Var (Short «bvi_tailrec_last1»); Var (Short «v41»)])
                                   [(Pcon (SOME (Short «None»)) [],Var (Short «v86»));
                                    (Pcon (SOME (Short «Some»)) [Pvar «v39»],
                                     App Opapp [Var (Short «fst»); Var (Short «v39»)])])
                                (Let (SOME «v37»)
                                   (App Opapp
                                      [Var (Long «List» (Short «hd»));
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «bvi_tailrec_scan_expr»);
                                                App ListAppend [Var (Short «v40»); Var (Short «v38»)]];
                                             Var (Short «v87»)];
                                          Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]]])
                                   (Mat (Var (Short «v37»))
                                      [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                        Mat (Var (Short «v35»))
                                          [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                            Mat (Var (Short «v33»))
                                              [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                                Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «list_drop»);
                                                            App Opapp
                                                              [Var (Long «List» (Short «length»)); Var (Short «v41»)]];
                                                         Var (Short «v36»)];
                                                      Con NONE
                                                        [Var (Short «v34»);
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v31»)]]];
                                                   Con (SOME (Short «[]»)) []])])])])))));
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v44»],
                        Con (SOME (Short «::»))
                          [Con NONE
                             [Var (Short «v86»);
                              Con NONE
                                [Con (SOME (Short «Any»)) [];
                                 Con NONE
                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v45»],
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v86»)]; Var (Short «v87»)];
                           Con (SOME (Short «::»)) [Var (Short «v45»); Con (SOME (Short «[]»)) []]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                          [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»],
                        Con (SOME (Short «::»))
                          [Con NONE
                             [Var (Short «v86»);
                              Con NONE
                                [Con (SOME (Short «Any»)) [];
                                 Con NONE
                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v52»; Pvar «v51»],
                        Let (SOME «v50»)
                          (If
                             (App (Test (Compare Lt) IntT)
                                [Var (Short «v51»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v86»)]])
                             (App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v51»)]; Var (Short «v86»)])
                             (Con (SOME (Short «Any»)) []))
                          (Con (SOME (Short «::»))
                             [Con NONE
                                [Var (Short «v86»);
                                 Con NONE
                                   [Var (Short «v50»);
                                    Con NONE
                                      [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                       Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]));
                       (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v68»; Pvar «v67»],
                        Let (SOME «v66») (App Opapp [Var (Short «bvi_tailrec_from_op»); Var (Short «v68»)])
                          (Let (SOME «v65») (App Opapp [Var (Short «bvi_tailrec_op_type»); Var (Short «v66»)])
                             (Mat (Var (Short «v66»))
                                [(Pcon (SOME (Short «Plus»)) [],
                                  If
                                    (App Opapp
                                       [Var (Long «Option» (Short «isSome»));
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_tailrec_check_op»); Var (Short «v86»)];
                                                 Var (Short «v66»)]; Var (Short «v87»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]]])
                                    (Con (SOME (Short «::»))
                                       [Con NONE
                                          [Var (Short «v86»);
                                           Con NONE
                                             [Var (Short «v65»);
                                              Con NONE
                                                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                 Con (SOME (Short «Some»)) [Var (Short «v66»)]]]];
                                        Con (SOME (Short «[]»)) []])
                                    (If
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvi_tailrec_term_ok»); Var (Short «v86»)];
                                              Var (Short «v65»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]])
                                       (Mat
                                          (App Opapp
                                             [Var (Short «bvi_tailrec_get_bin_args»);
                                              Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                [Var (Short «v68»); Var (Short «v67»)]])
                                          [(Pcon (SOME (Short «None»)) [],
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «v86»);
                                                  Con NONE
                                                    [Con (SOME (Short «Any»)) [];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v55»],
                                            Mat (Var (Short «v55»))
                                              [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                                Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bvi_tailrec_update_context»);
                                                                  Var (Short «v65»)]; Var (Short «v86»)];
                                                            Var (Short «v54»)]; Var (Short «v53»)];
                                                      Con NONE
                                                        [Var (Short «v65»);
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)];
                                                            Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])])])
                                       (Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v86»);
                                              Con NONE
                                                [Con (SOME (Short «Any»)) [];
                                                 Con NONE
                                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])));
                                 (Pcon (SOME (Short «Times»)) [],
                                  If
                                    (App Opapp
                                       [Var (Long «Option» (Short «isSome»));
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_tailrec_check_op»); Var (Short «v86»)];
                                                 Var (Short «v66»)]; Var (Short «v87»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]]])
                                    (Con (SOME (Short «::»))
                                       [Con NONE
                                          [Var (Short «v86»);
                                           Con NONE
                                             [Var (Short «v65»);
                                              Con NONE
                                                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                 Con (SOME (Short «Some»)) [Var (Short «v66»)]]]];
                                        Con (SOME (Short «[]»)) []])
                                    (If
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvi_tailrec_term_ok»); Var (Short «v86»)];
                                              Var (Short «v65»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]])
                                       (Mat
                                          (App Opapp
                                             [Var (Short «bvi_tailrec_get_bin_args»);
                                              Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                [Var (Short «v68»); Var (Short «v67»)]])
                                          [(Pcon (SOME (Short «None»)) [],
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «v86»);
                                                  Con NONE
                                                    [Con (SOME (Short «Any»)) [];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v58»],
                                            Mat (Var (Short «v58»))
                                              [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                                                Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bvi_tailrec_update_context»);
                                                                  Var (Short «v65»)]; Var (Short «v86»)];
                                                            Var (Short «v57»)]; Var (Short «v56»)];
                                                      Con NONE
                                                        [Var (Short «v65»);
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)];
                                                            Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])])])
                                       (Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v86»);
                                              Con NONE
                                                [Con (SOME (Short «Any»)) [];
                                                 Con NONE
                                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])));
                                 (Pcon (SOME (Short «Append_1»)) [],
                                  If
                                    (App Opapp
                                       [Var (Long «Option» (Short «isSome»));
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_tailrec_check_op»); Var (Short «v86»)];
                                                 Var (Short «v66»)]; Var (Short «v87»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]]])
                                    (Con (SOME (Short «::»))
                                       [Con NONE
                                          [Var (Short «v86»);
                                           Con NONE
                                             [Var (Short «v65»);
                                              Con NONE
                                                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                 Con (SOME (Short «Some»)) [Var (Short «v66»)]]]];
                                        Con (SOME (Short «[]»)) []])
                                    (If
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvi_tailrec_term_ok»); Var (Short «v86»)];
                                              Var (Short «v65»)];
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]])
                                       (Mat
                                          (App Opapp
                                             [Var (Short «bvi_tailrec_get_bin_args»);
                                              Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                [Var (Short «v68»); Var (Short «v67»)]])
                                          [(Pcon (SOME (Short «None»)) [],
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «v86»);
                                                  Con NONE
                                                    [Con (SOME (Short «Any»)) [];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v61»],
                                            Mat (Var (Short «v61»))
                                              [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                                Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bvi_tailrec_update_context»);
                                                                  Var (Short «v65»)]; Var (Short «v86»)];
                                                            Var (Short «v60»)]; Var (Short «v59»)];
                                                      Con NONE
                                                        [Var (Short «v65»);
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)];
                                                            Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])])])
                                       (Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v86»);
                                              Con NONE
                                                [Con (SOME (Short «Any»)) [];
                                                 Con NONE
                                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])));
                                 (Pcon (SOME (Short «Noop»)) [],
                                  If
                                    (App Equality
                                       [App Opapp [Var (Short «bvi_tailrec_arg_ty»); Var (Short «v68»)];
                                        Con (SOME (Short «Int»)) []])
                                    (Mat
                                       (App Opapp
                                          [Var (Short «bvi_tailrec_get_bin_args»);
                                           Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                             [Var (Short «v68»); Var (Short «v67»)]])
                                       [(Pcon (SOME (Short «None»)) [],
                                         If (App Opapp [Var (Short «bvi_tailrec_is_const»); Var (Short «v68»)])
                                           (Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «v86»);
                                                  Con NONE
                                                    [Con (SOME (Short «Int»)) [];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])
                                           (Con (SOME (Short «::»))
                                              [Con NONE
                                                 [Var (Short «v86»);
                                                  Con NONE
                                                    [Con (SOME (Short «Any»)) [];
                                                     Con NONE
                                                       [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                        Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]));
                                        (Pcon (SOME (Short «Some»)) [Pvar «v64»],
                                         Mat (Var (Short «v64»))
                                           [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                                             If
                                               (App (Arith Not BoolT)
                                                  [App Opapp [Var (Short «bvi_tailrec_is_const»); Var (Short «v68»)]])
                                               (Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bvi_tailrec_update_context»);
                                                                  Con (SOME (Short «Int»)) []]; Var (Short «v86»)];
                                                            Var (Short «v63»)]; Var (Short «v62»)];
                                                      Con NONE
                                                        [Con (SOME (Short «Any»)) [];
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)];
                                                            Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])
                                               (Con (SOME (Short «::»))
                                                  [Con NONE
                                                     [Var (Short «v86»);
                                                      Con NONE
                                                        [Con (SOME (Short «Any»)) [];
                                                         Con NONE
                                                           [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit 0); Lit (IntLit 0)];
                                                            Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]))])])
                                    (If
                                       (Log Andalso
                                          (App Equality
                                             [Var (Short «v68»);
                                              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Lit (IntLit 0)]]])
                                          (App Equality [Var (Short «v67»); Con (SOME (Short «[]»)) []]))
                                       (Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v86»);
                                              Con NONE
                                                [Con (SOME (Short «List_1»)) [];
                                                 Con NONE
                                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])
                                       (Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v86»);
                                              Con NONE
                                                [Con (SOME (Short «Any»)) [];
                                                 Con NONE
                                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])))])));
                       (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                          [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
                        Con (SOME (Short «::»))
                          [Con NONE
                             [Var (Short «v86»);
                              Con NONE
                                [Con (SOME (Short «Any»)) [];
                                 Con NONE
                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v74»],
                        Con (SOME (Short «::»))
                          [Con NONE
                             [Var (Short «v86»);
                              Con NONE
                                [Con (SOME (Short «Any»)) [];
                                 Con NONE
                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                    Con (SOME (Short «None»)) []]]]; Con (SOME (Short «[]»)) []])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v83»; Pvar «v82»],
                    Let (SOME «v81»)
                      (App Opapp
                         [Var (Long «List» (Short «hd»));
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v86»)]; Var (Short «v87»)];
                             Con (SOME (Short «::»)) [Var (Short «v85»); Con (SOME (Short «[]»)) []]]])
                      (Mat (Var (Short «v81»))
                         [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                           Mat (Var (Short «v79»))
                             [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                               Mat (Var (Short «v77»))
                                 [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [Var (Short «v80»);
                                         Con NONE [Var (Short «v78»); Con NONE [Var (Short «v76»); Var (Short «v75»)]]];
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v80»)];
                                            Var (Short «v87»)];
                                         Con (SOME (Short «::»)) [Var (Short «v83»); Var (Short «v82»)]]])])])]))])])))]
    «bvi_tailrec_scan_expr» -/
def bvi_tailrec_scan_expr_v : v :=
  Recclosure (merge_env from_bvlProg_env_87 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_scan_expr"), implode (lit "v86"),
        Fun (implode (lit "v87"))
          (Fun (implode (lit "v88"))
            (Mat (Ident («namespace».Short (implode (lit "v88"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                  Mat (Ident («namespace».Short (implode (lit "v84"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v85"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [Pvar (implode (lit "v2"))],
                              Let (some (implode (lit "v1")))
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v86")))]])
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "list_el"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v86")))])
                                  (Con (some («namespace».Short (implode (lit "Any")))) []))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Ident («namespace».Short (implode (lit "v86"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Con none
                                              [App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "None")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_3")))))
                                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              Let (some (implode (lit "v27")))
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "hd")))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                                Ident («namespace».Short (implode (lit "v86")))],
                                            Ident («namespace».Short (implode (lit "v87")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v30"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                  [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                      Mat (Ident («namespace».Short (implode (lit "v25"))))
                                        [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                            Mat (Ident («namespace».Short (implode (lit "v23"))))
                                              [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                  Let (some (implode (lit "v20")))
                                                    (App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "hd")))),
                                                        App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "bvi_tailrec_scan_expr"))),
                                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                                Ident («namespace».Short (implode (lit "v87")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v29"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]])
                                                    (Mat (Ident («namespace».Short (implode (lit "v20"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v17")),
                                                                    Pvar (implode (lit "v16"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v16"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v15")),
                                                                          Pvar (implode (lit "v14"))],
                                                                      Let (some (implode (lit "v13")))
                                                                        (App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "hd")))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "bvi_tailrec_scan_expr"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v26")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v87")))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v28"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]])
                                                                        (Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v13"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v12")),
                                                                                  Pvar (implode (lit "v11"))],
                                                                              Mat
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11"))))
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v10")),
                                                                                        Pvar (implode (lit "v9"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v9"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v8")),
                                                                                              Pvar
                                                                                                (implode (lit "v7"))],
                                                                                          Let
                                                                                            (some (implode (lit "v5")))
                                                                                            (Mat
                                                                                              (Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v14"))))
                                                                                              [(Pcon
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "None"))))
                                                                                                    [],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v7")))),
                                                                                                (Pcon
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Some"))))
                                                                                                    [Pvar
                                                                                                        (implode
                                                                                                          (lit "v6"))],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v14"))))])
                                                                                            (Let
                                                                                              (some
                                                                                                (implode (lit "v3")))
                                                                                              (Mat
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v5"))))
                                                                                                [(Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "None"))))
                                                                                                      [],
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "bvi_tailrec_decide_ty"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v17")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v10")))]),
                                                                                                  (Pcon
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Some"))))
                                                                                                      [Pvar
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v4"))],
                                                                                                    App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "bvi_tailrec_decide_ty"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v17")))],
                                                                                                        App Opapp
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "bvi_tailrec_decide_ty"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v10")))],
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "bvi_tailrec_op_type"))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v4")))]]])])
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con none
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "list_map2_2"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "bvi_tailrec_decide_ty")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v19")))],
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v12")))],
                                                                                                      Con none
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v3"))),
                                                                                                          Con none
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Long
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Option"))
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "isSome")))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v7")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v5")))]]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []])))])])]))])])]))])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_2")))))
                                [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                              Let (some (implode (lit "v41")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                            Ident («namespace».Short (implode (lit "v86")))],
                                        Ident («namespace».Short (implode (lit "v87")))],
                                    Ident («namespace».Short (implode (lit "v43")))])
                                (Let (some (implode (lit "v40")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "o"))),
                                                  Ident («namespace».Short (implode (lit "fst")))],
                                              Ident («namespace».Short (implode (lit "snd")))]],
                                      Ident («namespace».Short (implode (lit "v41")))])
                                  (Let (some (implode (lit "v38")))
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_last1"))),
                                          Ident («namespace».Short (implode (lit "v41")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Ident («namespace».Short (implode (lit "v86")))),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v39"))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "fst"))),
                                              Ident («namespace».Short (implode (lit "v39")))])])
                                    (Let (some (implode (lit "v37")))
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                                      App ListAppend
                                                        [Ident («namespace».Short (implode (lit "v40"))),
                                                          Ident («namespace».Short (implode (lit "v38")))]],
                                                  Ident («namespace».Short (implode (lit "v87")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v42"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                      (Mat (Ident («namespace».Short (implode (lit "v37"))))
                                        [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                            Mat (Ident («namespace».Short (implode (lit "v35"))))
                                              [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "list_drop"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v41")))]],
                                                                    Ident («namespace».Short (implode (lit "v36")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v34"))),
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v31")))]]],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []])])])]))))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_3")))))
                                [Pvar (implode (lit "v44"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v86"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Any")))) [],
                                          Con none
                                            [App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "None")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_3")))))
                                [Pvar (implode (lit "v45"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v87")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v45"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                                  Pvar (implode (lit "v46"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v86"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Any")))) [],
                                          Con none
                                            [App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "None")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_2")))))
                                [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                              Let (some (implode (lit "v50")))
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "v51"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v86")))]])
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "list_el"))),
                                          Ident («namespace».Short (implode (lit "v51")))],
                                      Ident («namespace».Short (implode (lit "v86")))])
                                  (Con (some («namespace».Short (implode (lit "Any")))) []))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Ident («namespace».Short (implode (lit "v86"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v50"))),
                                            Con none
                                              [App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "None")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                              Let (some (implode (lit "v66")))
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_from_op"))),
                                    Ident («namespace».Short (implode (lit "v68")))])
                                (Let (some (implode (lit "v65")))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_op_type"))),
                                      Ident («namespace».Short (implode (lit "v66")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                    [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
                                        If
                                          (App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Option"))
                                                  («namespace».Short (implode (lit "isSome")))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_tailrec_check_op"))),
                                                              Ident («namespace».Short (implode (lit "v86")))],
                                                          Ident («namespace».Short (implode (lit "v66")))],
                                                      Ident («namespace».Short (implode (lit "v87")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]]])
                                          (Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v86"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v65"))),
                                                      Con none
                                                        [App (Test (Compare Lt) IntT)
                                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Ident («namespace».Short (implode (lit "v66")))]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []])
                                          (If
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok"))),
                                                        Ident («namespace».Short (implode (lit "v86")))],
                                                    Ident («namespace».Short (implode (lit "v65")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Ident («namespace».Short (implode (lit "v68"))),
                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v86"))),
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v55"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "bvi_tailrec_update_context"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v65")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v86")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v54")))],
                                                                    Ident («namespace».Short (implode (lit "v53")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v65"))),
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []])])])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                        Con none
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]))),
                                      (Pcon (some («namespace».Short (implode (lit "Times")))) [],
                                        If
                                          (App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Option"))
                                                  («namespace».Short (implode (lit "isSome")))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_tailrec_check_op"))),
                                                              Ident («namespace».Short (implode (lit "v86")))],
                                                          Ident («namespace».Short (implode (lit "v66")))],
                                                      Ident («namespace».Short (implode (lit "v87")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]]])
                                          (Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v86"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v65"))),
                                                      Con none
                                                        [App (Test (Compare Lt) IntT)
                                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Ident («namespace».Short (implode (lit "v66")))]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []])
                                          (If
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok"))),
                                                        Ident («namespace».Short (implode (lit "v86")))],
                                                    Ident («namespace».Short (implode (lit "v65")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Ident («namespace».Short (implode (lit "v68"))),
                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v86"))),
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v58"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "bvi_tailrec_update_context"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v65")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v86")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v57")))],
                                                                    Ident («namespace».Short (implode (lit "v56")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v65"))),
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []])])])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                        Con none
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]))),
                                      (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
                                        If
                                          (App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Option"))
                                                  («namespace».Short (implode (lit "isSome")))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_tailrec_check_op"))),
                                                              Ident («namespace».Short (implode (lit "v86")))],
                                                          Ident («namespace».Short (implode (lit "v66")))],
                                                      Ident («namespace».Short (implode (lit "v87")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]]])
                                          (Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v86"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v65"))),
                                                      Con none
                                                        [App (Test (Compare Lt) IntT)
                                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Ident («namespace».Short (implode (lit "v66")))]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []])
                                          (If
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_term_ok"))),
                                                        Ident («namespace».Short (implode (lit "v86")))],
                                                    Ident («namespace».Short (implode (lit "v65")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Ident («namespace».Short (implode (lit "v68"))),
                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                            (Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_1")))))
                                                    [Ident («namespace».Short (implode (lit "v68"))),
                                                      Ident («namespace».Short (implode (lit "v67")))]])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v86"))),
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v61"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v61"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "bvi_tailrec_update_context"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v65")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v86")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v60")))],
                                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v65"))),
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []])])])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                        Con none
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]))),
                                      (Pcon (some («namespace».Short (implode (lit "Noop")))) [],
                                        If
                                          (App Equality
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_arg_ty"))),
                                                  Ident («namespace».Short (implode (lit "v68")))],
                                              Con (some («namespace».Short (implode (lit "Int")))) []])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tailrec_get_bin_args"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_1")))))
                                                  [Ident («namespace».Short (implode (lit "v68"))),
                                                    Ident («namespace».Short (implode (lit "v67")))]])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                If
                                                  (App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_is_const"))),
                                                      Ident («namespace».Short (implode (lit "v68")))])
                                                  (Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v86"))),
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "Int")))) [],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []])
                                                  (Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v86"))),
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                              Con none
                                                                [App (Test (Compare Lt) IntT)
                                                                    [Lit (IntLit (int_of_num 0)),
                                                                      Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []])),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v64"))],
                                                Mat (Ident («namespace».Short (implode (lit "v64"))))
                                                  [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                                      If
                                                        (App (Arith ast.Not BoolT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvi_tailrec_is_const"))),
                                                                Ident («namespace».Short (implode (lit "v68")))]])
                                                        (Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "bvi_tailrec_update_context"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Int"))))
                                                                                  []],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v86")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v63")))],
                                                                    Ident («namespace».Short (implode (lit "v62")))],
                                                                Con none
                                                                  [Con (some («namespace».Short (implode (lit "Any"))))
                                                                      [],
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []])
                                                        (Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Ident («namespace».Short (implode (lit "v86"))),
                                                                Con none
                                                                  [Con (some («namespace».Short (implode (lit "Any"))))
                                                                      [],
                                                                    Con none
                                                                      [App (Test (Compare Lt) IntT)
                                                                          [Lit (IntLit (int_of_num 0)),
                                                                            Lit (IntLit (int_of_num 0))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]))])])
                                          (If
                                            (Log Andalso
                                              (App Equality
                                                [Ident («namespace».Short (implode (lit "v68"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Blockop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Cons_1")))))
                                                        [Lit (IntLit (int_of_num 0))]]])
                                              (App Equality
                                                [Ident («namespace».Short (implode (lit "v67"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]))
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "List_1")))) [],
                                                        Con none
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v86"))),
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Any")))) [],
                                                        Con none
                                                          [App (Test (Compare Lt) IntT)
                                                              [Lit (IntLit (int_of_num 0)),
                                                                Lit (IntLit (int_of_num 0))],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []])))]))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Letcall")))))
                                [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                                  Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v86"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Any")))) [],
                                          Con none
                                            [App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "None")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Return_2")))))
                                [Pvar (implode (lit "v74"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v86"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Any")))) [],
                                          Con none
                                            [App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              Con (some («namespace».Short (implode (lit "None")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                        Let (some (implode (lit "v81")))
                          (App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                          Ident («namespace».Short (implode (lit "v86")))],
                                      Ident («namespace».Short (implode (lit "v87")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v85"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (Mat (Ident («namespace».Short (implode (lit "v81"))))
                            [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                Mat (Ident («namespace».Short (implode (lit "v79"))))
                                  [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                      Mat (Ident («namespace».Short (implode (lit "v77"))))
                                        [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v80"))),
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v78"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v76"))),
                                                            Ident («namespace».Short (implode (lit "v75")))]]],
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "bvi_tailrec_scan_expr"))),
                                                            Ident («namespace».Short (implode (lit "v80")))],
                                                        Ident («namespace».Short (implode (lit "v87")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Ident
                                                          («namespace».Short (implode (lit "v82")))]]])])])]))])])))]
    (implode (lit "bvi_tailrec_scan_expr"))

/- HOL4: from_bvlProg_env_88 = write «bvi_tailrec_scan_expr» bvi_tailrec_scan_expr_v from_bvlProg_env_87 -/
def from_bvlProg_env_88 : sem_env v :=
  write (implode (lit "bvi_tailrec_scan_expr")) bvi_tailrec_scan_expr_v from_bvlProg_env_87

/- HOL4: BVI_EXP_TYPE dummy bvi_tailrec_dummy_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_88 (merge_env from_bviProg_env_21 init_env))
      (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1234567890)]) (build_state (refs ++ refs') po')
      bvi_tailrec_dummy_v ∧
    (no_change_refs (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Lit (IntLit 1234567890)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def bvi_tailrec_dummy_v : v := (HOL.Aux.specPick fun x => BVI_EXP_TYPE dummy x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_88 (merge_env from_bviProg_env_21 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
            [Lit (IntLit (int_of_num 1234567890))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
              [Lit (IntLit (int_of_num 1234567890))]) →
          refs' = [])).val

/- HOL4: from_bvlProg_env_89 = write «bvi_tailrec_dummy» bvi_tailrec_dummy_v from_bvlProg_env_88 -/
def from_bvlProg_env_89 : sem_env v :=
  write (implode (lit "bvi_tailrec_dummy")) bvi_tailrec_dummy_v from_bvlProg_env_88

/- HOL4: bvi_tailrec_push_call_v =
  Closure (merge_env from_bvlProg_env_89 (merge_env from_bviProg_env_21 init_env)) «v14»
    (Fun «v15»
       (Fun «v16»
          (Fun «v17»
             (Fun «v18»
                (Mat
                   (Con NONE
                      [Var (Short «v15»); Con NONE [Var (Short «v16»); Con NONE [Var (Short «v17»); Var (Short «v18»)]]])
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Mat (Var (Short «v12»))
                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                         Mat (Var (Short «v10»))
                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                             Mat (Var (Short «v8»))
                               [(Pcon (SOME (Short «None»)) [],Var (Short «bvi_tailrec_dummy»));
                                (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                                 Mat (Var (Short «v7»))
                                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                     Mat (Var (Short «v5»))
                                       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                         Mat (Var (Short «v3»))
                                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                             Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                               [Var (Short «v6»); Con (SOME (Short «Some»)) [Var (Short «v14»)];
                                                App ListAppend
                                                  [Var (Short «v2»);
                                                   Con (SOME (Short «::»))
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «bvi_tailrec_apply_op»); Var (Short «v13»)];
                                                            Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                                              [Var (Short «v11»)]]; Var (Short «v9»)];
                                                      Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])])])])])])])]))))) -/
def bvi_tailrec_push_call_v : v :=
  Closure (merge_env from_bvlProg_env_89 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v15"))
      (Fun (implode (lit "v16"))
        (Fun (implode (lit "v17"))
          (Fun (implode (lit "v18"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v15"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v16"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v18")))]]])
              [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Mat (Ident («namespace».Short (implode (lit "v12"))))
                    [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Mat (Ident («namespace».Short (implode (lit "v8"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "bvi_tailrec_dummy")))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Call_3")))))
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Ident («namespace».Short (implode (lit "v14")))],
                                                          App ListAppend
                                                            [Ident («namespace».Short (implode (lit "v2"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "bvi_tailrec_apply_op"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v13")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_2")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))]],
                                                                      Ident («namespace».Short (implode (lit "v9")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))])])])])])])])])))))

/- HOL4: from_bvlProg_env_90 = write «bvi_tailrec_push_call» bvi_tailrec_push_call_v from_bvlProg_env_89 -/
def from_bvlProg_env_90 : sem_env v :=
  write (implode (lit "bvi_tailrec_push_call")) bvi_tailrec_push_call_v from_bvlProg_env_89

/- HOL4: bvi_tailrec_rewrite_v =
  Recclosure (merge_env from_bvlProg_env_90 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_rewrite»,«v68»,
      Fun «v69»
        (Fun «v70»
           (Fun «v66»
              (Fun «v71»
                 (Fun «v67»
                    (Mat (Var (Short «v67»))
                       [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v3»],
                         Con NONE
                           [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                            Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v3»)]]);
                        (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v26»; Pvar «v24»; Pvar «v23»],
                         Let (SOME «v22»)
                           (App Opapp
                              [Var (Short «fst»);
                               App Opapp
                                 [Var (Long «List» (Short «hd»));
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v71»)];
                                        Var (Short «v68»)];
                                     Con (SOME (Short «::»)) [Var (Short «v26»); Con (SOME (Short «[]»)) []]]]])
                           (Let (SOME «v21»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvi_tailrec_rewrite»); Var (Short «v68»)];
                                              Var (Short «v69»)]; Var (Short «v70»)]; Var (Short «v66»)];
                                     Var (Short «v22»)]; Var (Short «v24»)])
                              (Mat (Var (Short «v21»))
                                 [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                   Let (SOME «v18»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «bvi_tailrec_rewrite»); Var (Short «v68»)];
                                                     Var (Short «v69»)]; Var (Short «v70»)]; Var (Short «v66»)];
                                            Var (Short «v22»)]; Var (Short «v23»)])
                                     (Mat (Var (Short «v18»))
                                        [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                          Let (SOME «v15»)
                                            (If (Var (Short «v20»)) (Var (Short «v19»))
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «bvi_tailrec_apply_op»); Var (Short «v70»)];
                                                      Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                                        [Var (Short «v66»)]]; Var (Short «v24»)]))
                                            (Let (SOME «v14»)
                                               (If (Var (Short «v17»)) (Var (Short «v16»))
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «bvi_tailrec_apply_op»); Var (Short «v70»)];
                                                         Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                                           [Var (Short «v66»)]]; Var (Short «v23»)]))
                                               (Con NONE
                                                  [Log Orelse (Var (Short «v20»)) (Var (Short «v17»));
                                                   Con (SOME (Long «explorerProg» (Short «If_3»)))
                                                     [Var (Short «v26»); Var (Short «v15»); Var (Short «v14»)]])))]))])));
                        (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v42»; Pvar «v41»],
                         Let (SOME «v40»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v71»)]; Var (Short «v68»)];
                               Var (Short «v42»)])
                           (Let (SOME «v39»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     App Opapp [App Opapp [Var (Short «o»); Var (Short «fst»)]; Var (Short «snd»)]];
                                  Var (Short «v40»)])
                              (Let (SOME «v37»)
                                 (Mat (App Opapp [Var (Short «bvi_tailrec_last1»); Var (Short «v40»)])
                                    [(Pcon (SOME (Short «None»)) [],Var (Short «v71»));
                                     (Pcon (SOME (Short «Some»)) [Pvar «v38»],
                                      App Opapp [Var (Short «fst»); Var (Short «v38»)])])
                                 (Let (SOME «v36»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «bvi_tailrec_rewrite»); Var (Short «v68»)];
                                                    Var (Short «v69»)]; Var (Short «v70»)];
                                              App (Arith Add IntT)
                                                [Var (Short «v66»);
                                                 App Opapp [Var (Long «List» (Short «length»)); Var (Short «v42»)]]];
                                           App ListAppend [Var (Short «v39»); Var (Short «v37»)]]; Var (Short «v41»)])
                                    (Mat (Var (Short «v36»))
                                       [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                         Con NONE
                                           [Var (Short «v35»);
                                            Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                              [Var (Short «v42»); Var (Short «v34»)]])])))));
                        (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v49»],
                         Let (SOME «v48»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «bvi_tailrec_rewrite»); Var (Short «v68»)];
                                           Var (Short «v69»)]; Var (Short «v70»)]; Var (Short «v66»)];
                                  Var (Short «v71»)]; Var (Short «v49»)])
                           (Mat (Var (Short «v48»))
                              [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                Con NONE
                                  [Var (Short «v47»);
                                   Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v46»)]])]));
                        (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v57»; Pvar «v56»],
                         Con NONE
                           [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                            Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v57»); Var (Short «v56»)]]);
                        (Pvar «v65»,
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «bvi_tailrec_check_op»); Var (Short «v71»)];
                                     Var (Short «v70»)]; Var (Short «v68»)]; Var (Short «v67»)])
                           [(Pcon (SOME (Short «None»)) [],
                             Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «bvi_tailrec_apply_op»); Var (Short «v70»)];
                                      Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v66»)]];
                                   Var (Short «v67»)]]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v64»],
                             Mat
                               (App Opapp
                                  [App Opapp [Var (Short «bvi_tailrec_opbinargs»); Var (Short «v70»)];
                                   Var (Short «v64»)])
                               [(Pcon (SOME (Short «None»)) [],
                                 Con NONE
                                   [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «bvi_tailrec_apply_op»); Var (Short «v70»)];
                                          Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v66»)]];
                                       Var (Short «v64»)]]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v63»],
                                 Mat (Var (Short «v63»))
                                   [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                                     Con NONE
                                       [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                        App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «bvi_tailrec_push_call»); Var (Short «v69»)];
                                                    Var (Short «v70»)]; Var (Short «v66»)]; Var (Short «v62»)];
                                           App Opapp [Var (Short «bvi_tailrec_args_from»); Var (Short «v61»)]]])])])])]))))))]
    «bvi_tailrec_rewrite» -/
def bvi_tailrec_rewrite_v : v :=
  Recclosure (merge_env from_bvlProg_env_90 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_rewrite"), implode (lit "v68"),
        Fun (implode (lit "v69"))
          (Fun (implode (lit "v70"))
            (Fun (implode (lit "v66"))
              (Fun (implode (lit "v71"))
                (Fun (implode (lit "v67"))
                  (Mat (Ident («namespace».Short (implode (lit "v67"))))
                    [(Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_2")))))
                          [Pvar (implode (lit "v3"))],
                        Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Ident («namespace».Short (implode (lit "v3")))]]),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_3")))))
                          [Pvar (implode (lit "v26")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Let (some (implode (lit "v22")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                              Ident («namespace».Short (implode (lit "v71")))],
                                          Ident («namespace».Short (implode (lit "v68")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Let (some (implode (lit "v21")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_rewrite"))),
                                                    Ident («namespace».Short (implode (lit "v68")))],
                                                Ident («namespace».Short (implode (lit "v69")))],
                                            Ident («namespace».Short (implode (lit "v70")))],
                                        Ident («namespace».Short (implode (lit "v66")))],
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Ident («namespace».Short (implode (lit "v24")))])
                            (Mat (Ident («namespace».Short (implode (lit "v21"))))
                              [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                  Let (some (implode (lit "v18")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "bvi_tailrec_rewrite"))),
                                                            Ident («namespace».Short (implode (lit "v68")))],
                                                        Ident («namespace».Short (implode (lit "v69")))],
                                                    Ident («namespace».Short (implode (lit "v70")))],
                                                Ident («namespace».Short (implode (lit "v66")))],
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Ident («namespace».Short (implode (lit "v23")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                      [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                          Let (some (implode (lit "v15")))
                                            (If (Ident («namespace».Short (implode (lit "v20"))))
                                              (Ident («namespace».Short (implode (lit "v19"))))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                                          Ident («namespace».Short (implode (lit "v70")))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Var_2")))))
                                                        [Ident («namespace».Short (implode (lit "v66")))]],
                                                  Ident («namespace».Short (implode (lit "v24")))]))
                                            (Let (some (implode (lit "v14")))
                                              (If (Ident («namespace».Short (implode (lit "v17"))))
                                                (Ident («namespace».Short (implode (lit "v16"))))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "bvi_tailrec_apply_op"))),
                                                            Ident («namespace».Short (implode (lit "v70")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_2")))))
                                                          [Ident («namespace».Short (implode (lit "v66")))]],
                                                    Ident («namespace».Short (implode (lit "v23")))]))
                                              (Con none
                                                [Log Orelse (Ident («namespace».Short (implode (lit "v20"))))
                                                    (Ident («namespace».Short (implode (lit "v17")))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "If_3")))))
                                                    [Ident («namespace».Short (implode (lit "v26"))),
                                                      Ident («namespace».Short (implode (lit "v15"))),
                                                      Ident («namespace».Short (implode (lit "v14")))]])))]))]))),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Let_2")))))
                          [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                        Let (some (implode (lit "v40")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                                      Ident («namespace».Short (implode (lit "v71")))],
                                  Ident («namespace».Short (implode (lit "v68")))],
                              Ident («namespace».Short (implode (lit "v42")))])
                          (Let (some (implode (lit "v39")))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "o"))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "snd")))]],
                                Ident («namespace».Short (implode (lit "v40")))])
                            (Let (some (implode (lit "v37")))
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_last1"))),
                                    Ident («namespace».Short (implode (lit "v40")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v71")))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v38"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "fst"))),
                                        Ident («namespace».Short (implode (lit "v38")))])])
                              (Let (some (implode (lit "v36")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_rewrite"))),
                                                        Ident («namespace».Short (implode (lit "v68")))],
                                                    Ident («namespace».Short (implode (lit "v69")))],
                                                Ident («namespace».Short (implode (lit "v70")))],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v66"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v42")))]]],
                                        App ListAppend
                                          [Ident («namespace».Short (implode (lit "v39"))),
                                            Ident («namespace».Short (implode (lit "v37")))]],
                                    Ident («namespace».Short (implode (lit "v41")))])
                                (Mat (Ident («namespace».Short (implode (lit "v36"))))
                                  [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v35"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let_2")))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v34")))]])]))))),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_3")))))
                          [Pvar (implode (lit "v49"))],
                        Let (some (implode (lit "v48")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_rewrite"))),
                                                  Ident («namespace».Short (implode (lit "v68")))],
                                              Ident («namespace».Short (implode (lit "v69")))],
                                          Ident («namespace».Short (implode (lit "v70")))],
                                      Ident («namespace».Short (implode (lit "v66")))],
                                  Ident («namespace».Short (implode (lit "v71")))],
                              Ident («namespace».Short (implode (lit "v49")))])
                          (Mat (Ident («namespace».Short (implode (lit "v48"))))
                            [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v47"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tick_3")))))
                                      [Ident («namespace».Short (implode (lit "v46")))]])])),
                      (Pcon
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Force_2")))))
                          [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                        Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_2")))))
                              [Ident («namespace».Short (implode (lit "v57"))),
                                Ident («namespace».Short (implode (lit "v56")))]]),
                      (Pvar (implode (lit "v65")),
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_check_op"))),
                                          Ident («namespace».Short (implode (lit "v71")))],
                                      Ident («namespace».Short (implode (lit "v70")))],
                                  Ident («namespace».Short (implode (lit "v68")))],
                              Ident («namespace».Short (implode (lit "v67")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con none
                                [App (Test (Compare Lt) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                              Ident («namespace».Short (implode (lit "v70")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_2")))))
                                            [Ident («namespace».Short (implode (lit "v66")))]],
                                      Ident («namespace».Short (implode (lit "v67")))]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v64"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_opbinargs"))),
                                        Ident («namespace».Short (implode (lit "v70")))],
                                    Ident («namespace».Short (implode (lit "v64")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con none
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_apply_op"))),
                                                    Ident («namespace».Short (implode (lit "v70")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_2")))))
                                                  [Ident («namespace».Short (implode (lit "v66")))]],
                                            Ident («namespace».Short (implode (lit "v64")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v63"))],
                                    Mat (Ident («namespace».Short (implode (lit "v63"))))
                                      [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                          Con none
                                            [App (Test (Compare Leq) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvi_tailrec_push_call"))),
                                                                  Ident («namespace».Short (implode (lit "v69")))],
                                                              Ident («namespace».Short (implode (lit "v70")))],
                                                          Ident («namespace».Short (implode (lit "v66")))],
                                                      Ident («namespace».Short (implode (lit "v62")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_args_from"))),
                                                      Ident («namespace».Short (implode (lit "v61")))]]])])])])]))))))]
    (implode (lit "bvi_tailrec_rewrite"))

/- HOL4: from_bvlProg_env_91 = write «bvi_tailrec_rewrite» bvi_tailrec_rewrite_v from_bvlProg_env_90 -/
def from_bvlProg_env_91 : sem_env v :=
  write (implode (lit "bvi_tailrec_rewrite")) bvi_tailrec_rewrite_v from_bvlProg_env_90

/- HOL4: bvi_tailrec_has_rec_v =
  Recclosure (merge_env from_bvlProg_env_91 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_has_rec»,«v27»,
      Fun «v28»
        (Mat (Var (Short «v28»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
             Mat (Var (Short «v25»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v26»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                     If
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                           Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                           Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
                     App Opapp
                       [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                        Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
                     App Opapp
                       [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                        Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v16»; Pvar «v15»],
                     If
                       (App Opapp
                          [App Opapp
                             [Var (Long «List» (Short «exists»));
                              App Opapp [Var (Short «bvi_tailrec_is_rec»); Var (Short «v27»)]]; Var (Short «v15»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)]; Var (Short «v15»)]));
                    (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                       [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v22»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
                 If
                   (App Opapp
                      [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                       Con (SOME (Short «::»)) [Var (Short «v26»); Con (SOME (Short «[]»)) []]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                   (App Opapp
                      [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v27»)];
                       Con (SOME (Short «::»)) [Var (Short «v24»); Var (Short «v23»)]]))])]))] «bvi_tailrec_has_rec» -/
def bvi_tailrec_has_rec_v : v :=
  Recclosure (merge_env from_bvlProg_env_91 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_has_rec"), implode (lit "v27"),
        Fun (implode (lit "v28"))
          (Mat (Ident («namespace».Short (implode (lit "v28"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                Mat (Ident («namespace».Short (implode (lit "v25"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v26"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_2")))))
                              [Pvar (implode (lit "v1"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_3")))))
                              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_2")))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_3")))))
                              [Pvar (implode (lit "v7"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_3")))))
                              [Pvar (implode (lit "v8"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_3")))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                                Pvar (implode (lit "v9"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_2")))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_1")))))
                              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "exists")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tailrec_is_rec"))),
                                          Ident («namespace».Short (implode (lit "v27")))]],
                                  Ident («namespace».Short (implode (lit "v15")))])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Ident («namespace».Short (implode (lit "v15")))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letcall")))))
                              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                                Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Return_2")))))
                              [Pvar (implode (lit "v22"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                      If
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v26"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
                                Ident («namespace».Short (implode (lit "v27")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v24"))),
                                Ident («namespace».Short (implode (lit "v23")))]]))])]))]
    (implode (lit "bvi_tailrec_has_rec"))

/- HOL4: from_bvlProg_env_92 = write «bvi_tailrec_has_rec» bvi_tailrec_has_rec_v from_bvlProg_env_91 -/
def from_bvlProg_env_92 : sem_env v :=
  write (implode (lit "bvi_tailrec_has_rec")) bvi_tailrec_has_rec_v from_bvlProg_env_91

/- HOL4: bvi_tailrec_has_rec1_v =
  Closure (merge_env from_bvlProg_env_92 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Short «bvi_tailrec_has_rec»); Var (Short «v1»)];
           Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])) -/
def bvi_tailrec_has_rec1_v : v :=
  Closure (merge_env from_bvlProg_env_92 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec"))),
              Ident («namespace».Short (implode (lit "v1")))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v2"))), Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: from_bvlProg_env_93 = write «bvi_tailrec_has_rec1» bvi_tailrec_has_rec1_v from_bvlProg_env_92 -/
def from_bvlProg_env_93 : sem_env v :=
  write (implode (lit "bvi_tailrec_has_rec1")) bvi_tailrec_has_rec1_v from_bvlProg_env_92

/- HOL4: bvi_tailrec_check_exp_v =
  Closure (merge_env from_bvlProg_env_93 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Fun «v11»
       (Fun «v12»
          (If
             (App (Arith Not BoolT)
                [App Opapp [App Opapp [Var (Short «bvi_tailrec_has_rec1»); Var (Short «v13»)]; Var (Short «v12»)]])
             (Con (SOME (Short «None»)) [])
             (Let (SOME «v10»)
                (App Opapp
                   [App Opapp [Var (Short «rich_list_replicate_4»); Var (Short «v11»)]; Con (SOME (Short «Any»)) []])
                (Mat
                   (App Opapp
                      [App Opapp [App Opapp [Var (Short «bvi_tailrec_scan_expr»); Var (Short «v10»)]; Var (Short «v13»)];
                       Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v9»))
                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                         Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Mat (Var (Short «v4»))
                               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                 Mat (Var (Short «v2»))
                                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                     If
                                       (App (Arith Not BoolT)
                                          [App Equality
                                             [Var (Short «v5»);
                                              App Opapp [Var (Short «bvi_tailrec_op_type»); Var (Short «v1»)]]])
                                       (Con (SOME (Short «None»)) []) (Var (Short «v2»)))])])])])]))))) -/
def bvi_tailrec_check_exp_v : v :=
  Closure (merge_env from_bvlProg_env_93 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v12"))
        (If
          (App (Arith ast.Not BoolT)
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_tailrec_has_rec1"))),
                      Ident («namespace».Short (implode (lit "v13")))],
                  Ident («namespace».Short (implode (lit "v12")))]])
          (Con (some («namespace».Short (implode (lit "None")))) [])
          (Let (some (implode (lit "v10")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_replicate_4"))),
                    Ident («namespace».Short (implode (lit "v11")))],
                Con (some («namespace».Short (implode (lit "Any")))) []])
            (Mat
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tailrec_scan_expr"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v13")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v12"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    Mat (Ident («namespace».Short (implode (lit "v2"))))
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v1"))],
                                          If
                                            (App (Arith ast.Not BoolT)
                                              [App Equality
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_op_type"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]])
                                            (Con (some («namespace».Short (implode (lit "None")))) [])
                                            (Ident («namespace».Short (implode (lit "v2")))))])])])])])))))

/- HOL4: from_bvlProg_env_94 = write «bvi_tailrec_check_exp» bvi_tailrec_check_exp_v from_bvlProg_env_93 -/
def from_bvlProg_env_94 : sem_env v :=
  write (implode (lit "bvi_tailrec_check_exp")) bvi_tailrec_check_exp_v from_bvlProg_env_93

/- HOL4: bvi_tailrec_let_wrap_v =
  Closure (merge_env from_bvlProg_env_94 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v4»
       (Fun «v3»
          (Con (SOME (Long «explorerProg» (Short «Let_2»)))
             [App ListAppend
                [App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «genlist»));
                       Fun «v1» (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)])];
                    Var (Short «v2»)]; Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]];
              Var (Short «v3»)]))) -/
def bvi_tailrec_let_wrap_v : v :=
  Closure (merge_env from_bvlProg_env_94 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
          [App ListAppend
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                        Fun (implode (lit "v1"))
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Ident («namespace».Short (implode (lit "v1")))])],
                    Ident («namespace».Short (implode (lit "v2")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]],
            Ident («namespace».Short (implode (lit "v3")))])))

/- HOL4: from_bvlProg_env_95 = write «bvi_tailrec_let_wrap» bvi_tailrec_let_wrap_v from_bvlProg_env_94 -/
def from_bvlProg_env_95 : sem_env v :=
  write (implode (lit "bvi_tailrec_let_wrap")) bvi_tailrec_let_wrap_v from_bvlProg_env_94

/- HOL4: bvi_tailrec_id_from_op_v =
  Closure (merge_env from_bvlProg_env_95 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Plus»)) [],
         Con (SOME (Long «explorerProg» (Short «Op_1»)))
           [Con (SOME (Long «explorerProg» (Short «Intop»)))
              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Times»)) [],
         Con (SOME (Long «explorerProg» (Short «Op_1»)))
           [Con (SOME (Long «explorerProg» (Short «Intop»)))
              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Append_1»)) [],
         Con (SOME (Long «explorerProg» (Short «Op_1»)))
           [Con (SOME (Long «explorerProg» (Short «Blockop»)))
              [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «backend_common_nil_tag»)]];
            Con (SOME (Short «[]»)) []]); (Pcon (SOME (Short «Noop»)) [],Var (Short «bvi_tailrec_dummy»))]) -/
def bvi_tailrec_id_from_op_v : v :=
  Closure (merge_env from_bvlProg_env_95 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Plus")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Times")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 1))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Append_1")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Ident («namespace».Short (implode (lit "backend_common_nil_tag")))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Noop")))) [],
          Ident («namespace».Short (implode (lit "bvi_tailrec_dummy"))))])

/- HOL4: from_bvlProg_env_96 = write «bvi_tailrec_id_from_op» bvi_tailrec_id_from_op_v from_bvlProg_env_95 -/
def from_bvlProg_env_96 : sem_env v :=
  write (implode (lit "bvi_tailrec_id_from_op")) bvi_tailrec_id_from_op_v from_bvlProg_env_95

/- HOL4: bvi_tailrec_compile_exp_v =
  Closure (merge_env from_bvlProg_env_96 (merge_env from_bviProg_env_21 init_env)) «v10»
    (Fun «v7»
       (Fun «v8»
          (Fun «v9»
             (Mat
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «bvi_tailrec_check_exp»); Var (Short «v10»)]; Var (Short «v8»)];
                    Var (Short «v9»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                  Let (SOME «v5»)
                    (App Opapp
                       [App Opapp [Var (Short «rich_list_replicate_4»); Var (Short «v8»)]; Con (SOME (Short «Any»)) []])
                    (Let (SOME «v4»)
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_tailrec_rewrite»); Var (Short «v10»)];
                                       Var (Short «v7»)]; Var (Short «v6»)]; Var (Short «v8»)]; Var (Short «v5»)];
                           Var (Short «v9»)])
                       (Mat (Var (Short «v4»))
                          [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                            Let (SOME «v1»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «bvi_tailrec_let_wrap»); Var (Short «v8»)];
                                     App Opapp [Var (Short «bvi_tailrec_id_from_op»); Var (Short «v6»)]];
                                  Var (Short «v2»)])
                              (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v1»); Var (Short «v2»)]]))])))])))) -/
def bvi_tailrec_compile_exp_v : v :=
  Closure (merge_env from_bvlProg_env_96 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v9"))
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvi_tailrec_check_exp"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v9")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "rich_list_replicate_4"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "Any")))) []])
                  (Let (some (implode (lit "v4")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_tailrec_rewrite"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (Mat (Ident («namespace».Short (implode (lit "v4"))))
                      [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          Let (some (implode (lit "v1")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_let_wrap"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_tailrec_id_from_op"))),
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]))])))]))))

/- HOL4: from_bvlProg_env_97 = write «bvi_tailrec_compile_exp» bvi_tailrec_compile_exp_v from_bvlProg_env_96 -/
def from_bvlProg_env_97 : sem_env v :=
  write (implode (lit "bvi_tailrec_compile_exp")) bvi_tailrec_compile_exp_v from_bvlProg_env_96

/- HOL4: NUM bvl_to_bvi_namespaces backend_common_bvl_to_bvi_namespaces_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_97 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 4)) (build_state (refs ++ refs') po') backend_common_bvl_to_bvi_namespaces_v ∧
    (no_change_refs (Lit (IntLit 4)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_bvl_to_bvi_namespaces_v : v := (HOL.Aux.specPick fun x => NUM bvl_to_bvi_namespaces x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_97 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 4))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 4))) → refs' = [])).val

/- HOL4: from_bvlProg_env_98 =
  write «backend_common_bvl_to_bvi_namespaces» backend_common_bvl_to_bvi_namespaces_v from_bvlProg_env_97 -/
def from_bvlProg_env_98 : sem_env v :=
  write (implode (lit "backend_common_bvl_to_bvi_namespaces")) backend_common_bvl_to_bvi_namespaces_v
    from_bvlProg_env_97

/- HOL4: backend_common_add_annotation_v =
  Closure (merge_env from_bvlProg_env_98 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Long «explorerProg» (Short «Metadata»))) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «explorerProg» (Short «Metadata»)))
              [Var (Short «v2»);
               App ListAppend [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]])])) -/
def backend_common_add_annotation_v : v :=
  Closure (merge_env from_bvlProg_env_98 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Metadata")))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Metadata")))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App ListAppend
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])]))

/- HOL4: from_bvlProg_env_99 = write «backend_common_add_annotation» backend_common_add_annotation_v from_bvlProg_env_98 -/
def from_bvlProg_env_99 : sem_env v :=
  write (implode (lit "backend_common_add_annotation")) backend_common_add_annotation_v from_bvlProg_env_98

/- HOL4: bvi_tailrec_compile_each_v =
  Recclosure (merge_env from_bvlProg_env_99 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tailrec_compile_each»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v18»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v14»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Mat (Var (Short «v12»))
                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «bvi_tailrec_compile_exp»); Var (Short «v15»)];
                                     Var (Short «v18»)]; Var (Short «v13»)]; Var (Short «v11»)])
                           [(Pcon (SOME (Short «None»)) [],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp [Var (Short «bvi_tailrec_compile_each»); Var (Short «v18»)];
                                   Var (Short «v16»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con NONE
                                      [Var (Short «v2»);
                                       Con (SOME (Short «::»))
                                         [Con NONE
                                            [Var (Short «v15»);
                                             Con NONE
                                               [Var (Short «v13»); Con NONE [Var (Short «v11»); Var (Short «v10»)]]];
                                          Var (Short «v1»)]])]));
                            (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                             Mat (Var (Short «v9»))
                               [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                 Let (SOME «v6»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «bvi_tailrec_compile_each»);
                                          App (Arith Add IntT)
                                            [Var (Short «v18»); Var (Short «backend_common_bvl_to_bvi_namespaces»)]];
                                       Var (Short «v16»)])
                                   (Mat (Var (Short «v6»))
                                      [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                        Con NONE
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Con NONE
                                                [Var (Short «v15»);
                                                 Con NONE
                                                   [Var (Short «v13»); Con NONE [Var (Short «v8»); Var (Short «v10»)]]];
                                              Con (SOME (Short «::»))
                                                [Con NONE
                                                   [Var (Short «v18»);
                                                    Con NONE
                                                      [App (Arith Add IntT) [Var (Short «v13»); Lit (IntLit 1)];
                                                       Con NONE
                                                         [Var (Short «v7»);
                                                          App Opapp
                                                            [App Opapp
                                                               [Var (Short «backend_common_add_annotation»);
                                                                Con (SOME (Long «explorerProg» (Short «Bvi_worker»))) []];
                                                             Var (Short «v10»)]]]]; Var (Short «v4»)]]])]))])])])])])]))]
    «bvi_tailrec_compile_each» -/
def bvi_tailrec_compile_each_v : v :=
  Recclosure (merge_env from_bvlProg_env_99 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tailrec_compile_each"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v18"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_tailrec_compile_exp"))),
                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                Ident («namespace».Short (implode (lit "v18")))],
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Let (some (implode (lit "v3")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tailrec_compile_each"))),
                                                  Ident («namespace».Short (implode (lit "v18")))],
                                              Ident («namespace».Short (implode (lit "v16")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v15"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v11"))),
                                                                    Ident («namespace».Short (implode (lit "v10")))]]],
                                                        Ident («namespace».Short (implode (lit "v1")))]])])),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v9"))],
                                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                              Let (some (implode (lit "v6")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "bvi_tailrec_compile_each"))),
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v18"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "backend_common_bvl_to_bvi_namespaces")))]],
                                                    Ident («namespace».Short (implode (lit "v16")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v5"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v15"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v13"))),
                                                                      Con none
                                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v10")))]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                                      Con none
                                                                        [App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v13"))),
                                                                              Lit (IntLit (int_of_num 1))],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7"))),
                                                                              App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "backend_common_add_annotation"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Bvi_worker")))))
                                                                                        []],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10")))]]]],
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v4")))]]])]))])])])])])]))]
    (implode (lit "bvi_tailrec_compile_each"))

/- HOL4: from_bvlProg_env_100 = write «bvi_tailrec_compile_each» bvi_tailrec_compile_each_v from_bvlProg_env_99 -/
def from_bvlProg_env_100 : sem_env v :=
  write (implode (lit "bvi_tailrec_compile_each")) bvi_tailrec_compile_each_v from_bvlProg_env_99

/- HOL4: bvi_tailrec_compile_prog_v =
  Closure (merge_env from_bvlProg_env_100 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If (Var (Short «v1»))
             (App Opapp [App Opapp [Var (Short «bvi_tailrec_compile_each»); Var (Short «v2»)]; Var (Short «v3»)])
             (Con NONE [Var (Short «v2»); Var (Short «v3»)])))) -/
def bvi_tailrec_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_100 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If (Ident («namespace».Short (implode (lit "v1"))))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bvi_tailrec_compile_each"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v3")))])
          (Con none [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_bvlProg_env_101 = write «bvi_tailrec_compile_prog» bvi_tailrec_compile_prog_v from_bvlProg_env_100 -/
def from_bvlProg_env_101 : sem_env v :=
  write (implode (lit "bvi_tailrec_compile_prog")) bvi_tailrec_compile_prog_v from_bvlProg_env_100

/- HOL4: bvi_inline_bvi_mk_tick_v =
  Closure (merge_env from_bvlProg_env_101 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «funpow»); Fun «v1» (Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v1»)])];
              Var (Short «v3»)]; Var (Short «v2»)])) -/
def bvi_inline_bvi_mk_tick_v : v :=
  Closure (merge_env from_bvlProg_env_101 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "funpow"))),
                  Fun (implode (lit "v1"))
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                      [Ident («namespace».Short (implode (lit "v1")))])],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_bvlProg_env_102 = write «bvi_inline_bvi_mk_tick» bvi_inline_bvi_mk_tick_v from_bvlProg_env_101 -/
def from_bvlProg_env_102 : sem_env v :=
  write (implode (lit "bvi_inline_bvi_mk_tick")) bvi_inline_bvi_mk_tick_v from_bvlProg_env_101

/- HOL4: bvi_inline_canonical_wrapper_v =
  Closure (merge_env from_bvlProg_env_102 (merge_env from_bviProg_env_21 init_env)) «v67»
    (Fun «v68»
       (Fun «v69»
          (Mat (Var (Short «v69»))
             [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v16»; Pvar «v15»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                 [Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»],
               Mat (Var (Short «v61»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v17»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v22»; Pvar «v21»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v23»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v24»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v30»; Pvar «v29»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v54»; Pvar «v53»],
                   Mat (Var (Short «v54»))
                     [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v31»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v32»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v33»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v34»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v49»],
                       Mat (Var (Short «v49»))
                         [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v37»],
                           Log Andalso
                             (Log Andalso
                                (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v63»); Var (Short «v67»)]])
                                (App Equality
                                   [Var (Short «v62»);
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «genlist»));
                                          Fun «v35»
                                            (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v35»)])];
                                       Var (Short «v68»)]]))
                             (App Equality
                                [Var (Short «v53»);
                                 App Opapp
                                   [Var (Long «List» (Short «rev»));
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «genlist»));
                                          Fun «v36»
                                            (Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v36»)])];
                                       Var (Short «v65»)]]]));
                          (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v38»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v40»; Pvar «v39»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v41»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v42»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v43»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v44»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v45»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v46»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v47»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v48»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                      (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v50»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v51»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                      (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v52»],
                       App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                  (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                     [Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»; Pvar «v55»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v60»],
                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
              (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v66»],
               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]))) -/
def bvi_inline_canonical_wrapper_v : v :=
  Closure (merge_env from_bvlProg_env_102 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v67"))
    (Fun (implode (lit "v68"))
      (Fun (implode (lit "v69"))
        (Mat (Ident («namespace».Short (implode (lit "v69"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                [Pvar (implode (lit "v8"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                  Pvar (implode (lit "v9"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63")),
                  Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
              Mat (Ident («namespace».Short (implode (lit "v61"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                      [Pvar (implode (lit "v17"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                      [Pvar (implode (lit "v23"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                      [Pvar (implode (lit "v24"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                        Pvar (implode (lit "v25"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                      [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                      [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                    Mat (Ident («namespace».Short (implode (lit "v54"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Label")))))
                            [Pvar (implode (lit "v31"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Ffi")))))
                            [Pvar (implode (lit "v32"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Pvar (implode (lit "v33"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Pvar (implode (lit "v34"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Pvar (implode (lit "v49"))],
                          Mat (Ident («namespace».Short (implode (lit "v49"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Cons_1")))))
                                  [Pvar (implode (lit "v37"))],
                                Log Andalso
                                  (Log Andalso
                                    (App (Arith ast.Not BoolT)
                                      [App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v63"))),
                                            Ident («namespace».Short (implode (lit "v67")))]])
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v62"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "genlist")))),
                                                Fun (implode (lit "v35"))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_2")))))
                                                    [Ident («namespace».Short (implode (lit "v35")))])],
                                            Ident («namespace».Short (implode (lit "v68")))]]))
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v53"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "rev")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "genlist")))),
                                                  Fun (implode (lit "v36"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_2")))))
                                                      [Ident («namespace».Short (implode (lit "v36")))])],
                                              Ident («namespace».Short (implode (lit "v65")))]]])),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Elemat")))))
                                  [Pvar (implode (lit "v38"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tagleneq_1")))))
                                  [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Leneq_1")))))
                                  [Pvar (implode (lit "v41"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tageq")))))
                                  [Pvar (implode (lit "v42"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Lengthblock")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Booltest")))))
                                  [Pvar (implode (lit "v43"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Boolnot")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Boundscheckblock")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Consextend")))))
                                  [Pvar (implode (lit "v44"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fromlist")))))
                                  [Pvar (implode (lit "v45"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Listappend")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Constant")))))
                                  [Pvar (implode (lit "v46"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Equal_2")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Polycompare")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Ptrequal")))))
                                  [],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Equalconst")))))
                                  [Pvar (implode (lit "v47"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Build")))))
                                  [Pvar (implode (lit "v48"))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Globop")))))
                            [Pvar (implode (lit "v50"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Memop")))))
                            [Pvar (implode (lit "v51"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Install")))))
                            [],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Thunkop")))))
                            [Pvar (implode (lit "v52"))],
                          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                      [Pvar (implode (lit "v59")), Pvar (implode (lit "v58")), Pvar (implode (lit "v57")),
                        Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Return_2")))))
                      [Pvar (implode (lit "v60"))],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [Pvar (implode (lit "v66"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])))

/- HOL4: from_bvlProg_env_103 = write «bvi_inline_canonical_wrapper» bvi_inline_canonical_wrapper_v from_bvlProg_env_102 -/
def from_bvlProg_env_103 : sem_env v :=
  write (implode (lit "bvi_inline_canonical_wrapper")) bvi_inline_canonical_wrapper_v from_bvlProg_env_102

/- HOL4: bvi_inline_wrapper_ok_v =
  Closure (merge_env from_bvlProg_env_103 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (App Opapp
             [App Opapp [App Opapp [Var (Short «bvi_inline_canonical_wrapper»); Var (Short «v3»)]; Var (Short «v1»)];
              Var (Short «v2»)]))) -/
def bvi_inline_wrapper_ok_v : v :=
  Closure (merge_env from_bvlProg_env_103 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bvi_inline_canonical_wrapper"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_bvlProg_env_104 = write «bvi_inline_wrapper_ok» bvi_inline_wrapper_ok_v from_bvlProg_env_103 -/
def from_bvlProg_env_104 : sem_env v :=
  write (implode (lit "bvi_inline_wrapper_ok")) bvi_inline_wrapper_ok_v from_bvlProg_env_103

/- HOL4: bvi_inline_inline_exp_v =
  Recclosure (merge_env from_bvlProg_env_104 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_inline_inline_exp»,«v29»,
      Fun «v30»
        (Mat (Var (Short «v30»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]);
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
             Con (SOME (Long «explorerProg» (Short «If_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v4»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v2»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v6»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v5»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
             Con (SOME (Long «explorerProg» (Short «Raise_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v7»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
             Con (SOME (Long «explorerProg» (Short «Tick_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v8»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»],
             Let (SOME «v14»)
               (App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v16»)])
               (Mat (Var (Short «v15»))
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (Var (Short «v17»))
                      [(Pcon (SOME (Short «None»)) [],
                        Con (SOME (Long «explorerProg» (Short «Call_3»)))
                          [Var (Short «v18»); Con (SOME (Short «None»)) []; Var (Short «v14»);
                           Con (SOME (Short «None»)) []]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                        Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v12»)]; Var (Short «v29»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Long «explorerProg» (Short «Call_3»)))
                              [Var (Short «v18»); Con (SOME (Short «Some»)) [Var (Short «v12»)]; Var (Short «v14»);
                               Con (SOME (Short «None»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                            Mat (Var (Short «v11»))
                              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                If
                                  (App (Test Equal IntT)
                                     [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v14»)];
                                      Var (Short «v10»)])
                                  (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                     [Var (Short «v14»);
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «bvi_inline_bvi_mk_tick»);
                                            App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]; Var (Short «v9»)]])
                                  (Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                     [Var (Short «v18»); Con (SOME (Short «Some»)) [Var (Short «v12»)];
                                      Var (Short «v14»); Con (SOME (Short «None»)) []]))])])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                    Con (SOME (Long «explorerProg» (Short «Call_3»)))
                      [Var (Short «v18»); Var (Short «v17»); Var (Short «v14»);
                       Con (SOME (Short «Some»))
                         [App Opapp
                            [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v13»)]]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v20»; Pvar «v19»],
             Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v20»); Var (Short «v19»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v22»; Pvar «v21»],
             Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Var (Short «v22»);
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v21»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
             Con (SOME (Long «explorerProg» (Short «Letcall»)))
               [Var (Short «v27»); Var (Short «v26»); Var (Short «v25»);
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v24»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v23»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v28»],
             Con (SOME (Long «explorerProg» (Short «Return_2»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v28»)]])]));
     («bvi_inline_inline_exps»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «bvi_inline_inline_exp» -/
def bvi_inline_inline_exp_v : v :=
  Recclosure (merge_env from_bvlProg_env_104 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_inline_inline_exp"), implode (lit "v29"),
        Fun (implode (lit "v30"))
          (Mat (Ident («namespace».Short (implode (lit "v30"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v5")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v7"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v7")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v8"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                    Pvar (implode (lit "v15"))],
                Let (some (implode (lit "v14")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                          Ident («namespace».Short (implode (lit "v29")))],
                      Ident («namespace».Short (implode (lit "v16")))])
                  (Mat (Ident («namespace».Short (implode (lit "v15"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Ident («namespace».Short (implode (lit "v18"))),
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Ident («namespace».Short (implode (lit "v14"))),
                                  Con (some («namespace».Short (implode (lit "None")))) []]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v12"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v29")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Call_3")))))
                                      [Ident («namespace».Short (implode (lit "v18"))),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v12")))],
                                        Ident («namespace».Short (implode (lit "v14"))),
                                        Con (some («namespace».Short (implode (lit "None")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                                    Mat (Ident («namespace».Short (implode (lit "v11"))))
                                      [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                          If
                                            (App (Test ast.Equal IntT)
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v14")))],
                                                Ident («namespace».Short (implode (lit "v10")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [Ident («namespace».Short (implode (lit "v14"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvi_inline_bvi_mk_tick"))),
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v18"))),
                                                            Lit (IntLit (int_of_num 1))]],
                                                    Ident («namespace».Short (implode (lit "v9")))]])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Call_3")))))
                                              [Ident («namespace».Short (implode (lit "v18"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v12")))],
                                                Ident («namespace».Short (implode (lit "v14"))),
                                                Con (some («namespace».Short (implode (lit "None")))) []]))])])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v13"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Ident («namespace».Short (implode (lit "v18"))),
                            Ident («namespace».Short (implode (lit "v17"))),
                            Ident («namespace».Short (implode (lit "v14"))),
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Ident («namespace».Short (implode (lit "v13")))]]])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Ident («namespace».Short (implode (lit "v20"))), Ident («namespace».Short (implode (lit "v19")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Ident («namespace».Short (implode (lit "v22"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v21")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                    Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Ident («namespace».Short (implode (lit "v27"))), Ident («namespace».Short (implode (lit "v26"))),
                    Ident («namespace».Short (implode (lit "v25"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v24")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v23")))]]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v28"))],
                Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v28")))]])])),
      (implode (lit "bvi_inline_inline_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "bvi_inline_inline_exp"))

/- HOL4: bvi_inline_inline_exps_v =
  Recclosure (merge_env from_bvlProg_env_104 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_inline_inline_exp»,«v29»,
      Fun «v30»
        (Mat (Var (Short «v30»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]);
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
             Con (SOME (Long «explorerProg» (Short «If_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v4»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v2»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
             Con (SOME (Long «explorerProg» (Short «Let_2»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v6»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v5»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
             Con (SOME (Long «explorerProg» (Short «Raise_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v7»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
             Con (SOME (Long «explorerProg» (Short «Tick_3»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v8»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»],
             Let (SOME «v14»)
               (App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v16»)])
               (Mat (Var (Short «v15»))
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (Var (Short «v17»))
                      [(Pcon (SOME (Short «None»)) [],
                        Con (SOME (Long «explorerProg» (Short «Call_3»)))
                          [Var (Short «v18»); Con (SOME (Short «None»)) []; Var (Short «v14»);
                           Con (SOME (Short «None»)) []]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                        Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v12»)]; Var (Short «v29»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Long «explorerProg» (Short «Call_3»)))
                              [Var (Short «v18»); Con (SOME (Short «Some»)) [Var (Short «v12»)]; Var (Short «v14»);
                               Con (SOME (Short «None»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                            Mat (Var (Short «v11»))
                              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                If
                                  (App (Test Equal IntT)
                                     [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v14»)];
                                      Var (Short «v10»)])
                                  (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                                     [Var (Short «v14»);
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «bvi_inline_bvi_mk_tick»);
                                            App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]; Var (Short «v9»)]])
                                  (Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                     [Var (Short «v18»); Con (SOME (Short «Some»)) [Var (Short «v12»)];
                                      Var (Short «v14»); Con (SOME (Short «None»)) []]))])])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                    Con (SOME (Long «explorerProg» (Short «Call_3»)))
                      [Var (Short «v18»); Var (Short «v17»); Var (Short «v14»);
                       Con (SOME (Short «Some»))
                         [App Opapp
                            [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v13»)]]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v20»; Pvar «v19»],
             Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v20»); Var (Short «v19»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v22»; Pvar «v21»],
             Con (SOME (Long «explorerProg» (Short «Op_1»)))
               [Var (Short «v22»);
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v21»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
             Con (SOME (Long «explorerProg» (Short «Letcall»)))
               [Var (Short «v27»); Var (Short «v26»); Var (Short «v25»);
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v24»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v29»)]; Var (Short «v23»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v28»],
             Con (SOME (Long «explorerProg» (Short «Return_2»)))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v29»)]; Var (Short «v28»)]])]));
     («bvi_inline_inline_exps»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «bvi_inline_inline_exps»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «bvi_inline_inline_exps» -/
def bvi_inline_inline_exps_v : v :=
  Recclosure (merge_env from_bvlProg_env_104 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_inline_inline_exp"), implode (lit "v29"),
        Fun (implode (lit "v30"))
          (Mat (Ident («namespace».Short (implode (lit "v30"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v5")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v7"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v7")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v8"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                    Pvar (implode (lit "v15"))],
                Let (some (implode (lit "v14")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                          Ident («namespace».Short (implode (lit "v29")))],
                      Ident («namespace».Short (implode (lit "v16")))])
                  (Mat (Ident («namespace».Short (implode (lit "v15"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_3")))))
                                [Ident («namespace».Short (implode (lit "v18"))),
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Ident («namespace».Short (implode (lit "v14"))),
                                  Con (some («namespace».Short (implode (lit "None")))) []]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v12"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v29")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Call_3")))))
                                      [Ident («namespace».Short (implode (lit "v18"))),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v12")))],
                                        Ident («namespace».Short (implode (lit "v14"))),
                                        Con (some («namespace».Short (implode (lit "None")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                                    Mat (Ident («namespace».Short (implode (lit "v11"))))
                                      [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                          If
                                            (App (Test ast.Equal IntT)
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v14")))],
                                                Ident («namespace».Short (implode (lit "v10")))])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let_2")))))
                                              [Ident («namespace».Short (implode (lit "v14"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvi_inline_bvi_mk_tick"))),
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v18"))),
                                                            Lit (IntLit (int_of_num 1))]],
                                                    Ident («namespace».Short (implode (lit "v9")))]])
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Call_3")))))
                                              [Ident («namespace».Short (implode (lit "v18"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v12")))],
                                                Ident («namespace».Short (implode (lit "v14"))),
                                                Con (some («namespace».Short (implode (lit "None")))) []]))])])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v13"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Call_3")))))
                          [Ident («namespace».Short (implode (lit "v18"))),
                            Ident («namespace».Short (implode (lit "v17"))),
                            Ident («namespace».Short (implode (lit "v14"))),
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                                        Ident («namespace».Short (implode (lit "v29")))],
                                    Ident («namespace».Short (implode (lit "v13")))]]])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Ident («namespace».Short (implode (lit "v20"))), Ident («namespace».Short (implode (lit "v19")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Ident («namespace».Short (implode (lit "v22"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v21")))]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                    Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Ident («namespace».Short (implode (lit "v27"))), Ident («namespace».Short (implode (lit "v26"))),
                    Ident («namespace».Short (implode (lit "v25"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v24")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v23")))]]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v28"))],
                Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v28")))]])])),
      (implode (lit "bvi_inline_inline_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exps"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "bvi_inline_inline_exps"))

/- HOL4: from_bvlProg_env_105 =
  write «bvi_inline_inline_exp» bvi_inline_inline_exp_v
    (write «bvi_inline_inline_exps» bvi_inline_inline_exps_v from_bvlProg_env_104) -/
def from_bvlProg_env_105 : sem_env v :=
  write (implode (lit "bvi_inline_inline_exp")) bvi_inline_inline_exp_v
    (write (implode (lit "bvi_inline_inline_exps")) bvi_inline_inline_exps_v from_bvlProg_env_104)

/- HOL4: bvi_inline_remove_ticks_exp_v =
  Recclosure (merge_env from_bvlProg_env_105 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_inline_remove_ticks_exp»,«v24»,
      Mat (Var (Short «v24»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v3»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v2»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Let_2»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v6»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v5»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Raise_3»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
          App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v8»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Call_3»)))
            [Lit (IntLit 0); Var (Short «v12»);
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v11»)];
             Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                 Con (SOME (Short «Some»)) [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v9»)]])]]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v15»; Pvar «v14»],
          Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v15»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «Op_1»)))
            [Var (Short «v17»); App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
            [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
          Con (SOME (Long «explorerProg» (Short «Letcall»)))
            [Var (Short «v22»); Lit (IntLit 0); Var (Short «v20»);
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v19»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v18»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Return_2»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v23»)]])]);
     («bvi_inline_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v1»)]])])] «bvi_inline_remove_ticks_exp» -/
def bvi_inline_remove_ticks_exp_v : v :=
  Recclosure (merge_env from_bvlProg_env_105 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_inline_remove_ticks_exp"), implode (lit "v24"),
        Mat (Ident («namespace».Short (implode (lit "v24"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                [Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                  Pvar (implode (lit "v10"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v12"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v11")))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v9")))]])]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 0)),
                  Ident («namespace».Short (implode (lit "v20"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v19")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v18")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [Pvar (implode (lit "v23"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v23")))]])]),
      (implode (lit "bvi_inline_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "bvi_inline_remove_ticks_exp"))

/- HOL4: bvi_inline_remove_ticks_exps_v =
  Recclosure (merge_env from_bvlProg_env_105 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_inline_remove_ticks_exp»,«v24»,
      Mat (Var (Short «v24»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «explorerProg» (Short «If_3»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v3»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v2»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Let_2»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v6»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v5»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Raise_3»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
          App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v8»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Call_3»)))
            [Lit (IntLit 0); Var (Short «v12»);
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v11»)];
             Mat (Var (Short «v10»))
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                 Con (SOME (Short «Some»)) [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v9»)]])]]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v15»; Pvar «v14»],
          Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v15»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «Op_1»)))
            [Var (Short «v17»); App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
            [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
          Con (SOME (Long «explorerProg» (Short «Letcall»)))
            [Var (Short «v22»); Lit (IntLit 0); Var (Short «v20»);
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v19»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v18»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Return_2»)))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v23»)]])]);
     («bvi_inline_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «bvi_inline_remove_ticks_exps»); Var (Short «v1»)]])])]
    «bvi_inline_remove_ticks_exps» -/
def bvi_inline_remove_ticks_exps_v : v :=
  Recclosure (merge_env from_bvlProg_env_105 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_inline_remove_ticks_exp"), implode (lit "v24"),
        Mat (Ident («namespace».Short (implode (lit "v24"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                [Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                  Pvar (implode (lit "v10"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v12"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v11")))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v9")))]])]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                [Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 0)),
                  Ident («namespace».Short (implode (lit "v20"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v19")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v18")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [Pvar (implode (lit "v23"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v23")))]])]),
      (implode (lit "bvi_inline_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_inline_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "bvi_inline_remove_ticks_exps"))

/- HOL4: from_bvlProg_env_106 =
  write «bvi_inline_remove_ticks_exp» bvi_inline_remove_ticks_exp_v
    (write «bvi_inline_remove_ticks_exps» bvi_inline_remove_ticks_exps_v from_bvlProg_env_105) -/
def from_bvlProg_env_106 : sem_env v :=
  write (implode (lit "bvi_inline_remove_ticks_exp")) bvi_inline_remove_ticks_exp_v
    (write (implode (lit "bvi_inline_remove_ticks_exps")) bvi_inline_remove_ticks_exps_v from_bvlProg_env_105)

/- HOL4: bvi_inline_inline_all_v =
  Recclosure (merge_env from_bvlProg_env_106 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_inline_inline_all»,«v14»,
      Fun «v15»
        (Mat (Var (Short «v15»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v14»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
             Mat (Var (Short «v13»))
               [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                 Mat (Var (Short «v10»))
                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v8»))
                       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                         Let (SOME «v5»)
                           (App Opapp
                              [App Opapp [Var (Short «bvi_inline_inline_exp»); Var (Short «v14»)]; Var (Short «v7»)])
                           (Let (SOME «v4»)
                              (If
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_inline_wrapper_ok»); Var (Short «v11»)];
                                        Var (Short «v9»)]; Var (Short «v5»)])
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)];
                                        Con NONE [Var (Short «v9»); Var (Short «v5»)]]; Var (Short «v14»)])
                                 (Var (Short «v14»)))
                              (Let (SOME «v3»)
                                 (App Opapp
                                    [App Opapp [Var (Short «bvi_inline_inline_all»); Var (Short «v4»)];
                                     Var (Short «v12»)])
                                 (Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [Var (Short «v2»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v11»);
                                               Con NONE
                                                 [Var (Short «v9»); Con NONE [Var (Short «v5»); Var (Short «v6»)]]];
                                            Var (Short «v1»)]])]))))])])])]))] «bvi_inline_inline_all» -/
def bvi_inline_inline_all_v : v :=
  Recclosure (merge_env from_bvlProg_env_106 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_inline_inline_all"), implode (lit "v14"),
        Fun (implode (lit "v15"))
          (Mat (Ident («namespace».Short (implode (lit "v15"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v14"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                      Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Let (some (implode (lit "v5")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_inline_inline_exp"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v7")))])
                                    (Let (some (implode (lit "v4")))
                                      (If
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvi_inline_wrapper_ok"))),
                                                    Ident («namespace».Short (implode (lit "v11")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v5")))])
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                    Ident («namespace».Short (implode (lit "v11")))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Ident («namespace».Short (implode (lit "v14")))))
                                      (Let (some (implode (lit "v3")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_inline_inline_all"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v12")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v11"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v9"))),
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                                  Ident («namespace».Short (implode (lit "v6")))]]],
                                                      Ident («namespace».Short (implode (lit "v1")))]])]))))])])])]))]
    (implode (lit "bvi_inline_inline_all"))

/- HOL4: from_bvlProg_env_107 = write «bvi_inline_inline_all» bvi_inline_inline_all_v from_bvlProg_env_106 -/
def from_bvlProg_env_107 : sem_env v :=
  write (implode (lit "bvi_inline_inline_all")) bvi_inline_inline_all_v from_bvlProg_env_106

/- HOL4: bvi_inline_compile_inc_v =
  Closure (merge_env from_bvlProg_env_107 (merge_env from_bviProg_env_21 init_env)) «v11»
    (Fun «v12»
       (Let (SOME «v10»)
          (App Opapp [App Opapp [Var (Short «bvi_inline_inline_all»); Var (Short «v11»)]; Var (Short «v12»)])
          (Mat (Var (Short «v10»))
             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
               Con NONE
                 [Var (Short «v9»);
                  App Opapp
                    [App Opapp
                       [Var (Long «List» (Short «map»));
                        Fun «v7»
                          (Mat (Var (Short «v7»))
                             [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                               Mat (Var (Short «v5»))
                                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                   Mat (Var (Short «v3»))
                                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                       Con NONE
                                         [Var (Short «v6»);
                                          Con NONE
                                            [Var (Short «v4»);
                                             Con NONE
                                               [App Opapp [Var (Short «bvi_inline_remove_ticks_exp»); Var (Short «v2»)];
                                                Var (Short «v1»)]]])])])])]; Var (Short «v8»)]])]))) -/
def bvi_inline_compile_inc_v : v :=
  Closure (merge_env from_bvlProg_env_107 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Let (some (implode (lit "v10")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "bvi_inline_inline_all"))),
                Ident («namespace».Short (implode (lit "v11")))],
            Ident («namespace».Short (implode (lit "v12")))])
        (Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con none
                [Ident («namespace».Short (implode (lit "v9"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v7"))
                            (Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v6"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                      Con none
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_inline_remove_ticks_exp"))),
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Ident («namespace».Short (implode (lit "v1")))]]])])])])],
                      Ident («namespace».Short (implode (lit "v8")))]])])))

/- HOL4: from_bvlProg_env_108 = write «bvi_inline_compile_inc» bvi_inline_compile_inc_v from_bvlProg_env_107 -/
def from_bvlProg_env_108 : sem_env v :=
  write (implode (lit "bvi_inline_compile_inc")) bvi_inline_compile_inc_v from_bvlProg_env_107

/- HOL4: bvi_inline_compile_prog_v =
  Closure (merge_env from_bvlProg_env_108 (merge_env from_bviProg_env_21 init_env)) «v1»
    (App Opapp [App Opapp [Var (Short «bvi_inline_compile_inc»); Con (SOME (Short «Ln»)) []]; Var (Short «v1»)]) -/
def bvi_inline_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_108 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "bvi_inline_compile_inc"))),
            Con (some («namespace».Short (implode (lit "Ln")))) []],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_bvlProg_env_109 = write «bvi_inline_compile_prog» bvi_inline_compile_prog_v from_bvlProg_env_108 -/
def from_bvlProg_env_109 : sem_env v :=
  write (implode (lit "bvi_inline_compile_prog")) bvi_inline_compile_prog_v from_bvlProg_env_108

/- HOL4: bvi_tmc_pure_op_v =
  Closure (merge_env from_bvlProg_env_109 (merge_env from_bviProg_env_21 init_env)) «v26»
    (Fun «v27»
       (Mat (Var (Short «v26»))
          [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v1»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v2»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v8»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v5»],
                Mat (Var (Short «v27»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp [Var (Short «backend_common_small_enough_int»); Var (Short «v5»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Long «explorerProg» (Short «Add_2»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Mult»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Div_2»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Mod»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Less_2»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Lesseq»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Greater_1»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Greatereq»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Issmallnum»))) [Pvar «v6»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Smallnum»))) [Pvar «v7»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v9»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v22»],
            Mat (Var (Short «v22»))
              [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v10»],
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v11»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v13»; Pvar «v12»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v14»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v15»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v16»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v17»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v18»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v19»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v20»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v21»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v23»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v24»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v25»],
            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def bvi_tmc_pure_op_v : v :=
  Closure (merge_env from_bvlProg_env_109 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v26"))
    (Fun (implode (lit "v27"))
      (Mat (Ident («namespace».Short (implode (lit "v26"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
              [Pvar (implode (lit "v1"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
              [Pvar (implode (lit "v2"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pvar (implode (lit "v8"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_small_enough_int"))),
                            Ident («namespace».Short (implode (lit "v5")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greater_1")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Issmallnum")))))
                    [Pvar (implode (lit "v6"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallnum")))))
                    [Pvar (implode (lit "v7"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
              [Pvar (implode (lit "v9"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Pvar (implode (lit "v22"))],
            Mat (Ident («namespace».Short (implode (lit "v22"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v10"))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                    [Pvar (implode (lit "v11"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Tagleneq_1")))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                    [Pvar (implode (lit "v14"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                    [Pvar (implode (lit "v15"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthblock")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                    [Pvar (implode (lit "v16"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckblock")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Consextend")))))
                    [Pvar (implode (lit "v17"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                    [Pvar (implode (lit "v18"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Listappend")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                    [Pvar (implode (lit "v19"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Polycompare")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                    [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Equalconst")))))
                    [Pvar (implode (lit "v20"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                    [Pvar (implode (lit "v21"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
              [Pvar (implode (lit "v23"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pvar (implode (lit "v24"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
              [],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
              [Pvar (implode (lit "v25"))],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_bvlProg_env_110 = write «bvi_tmc_pure_op» bvi_tmc_pure_op_v from_bvlProg_env_109 -/
def from_bvlProg_env_110 : sem_env v :=
  write (implode (lit "bvi_tmc_pure_op")) bvi_tmc_pure_op_v from_bvlProg_env_109

/- HOL4: bvi_tmc_pure_exps_v =
  Recclosure (merge_env from_bvlProg_env_110 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_pure_exps»,«v45»,
      Fun «v46»
        (Mat (Var (Short «v46»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v44»; Pvar «v43»],
             Mat (Var (Short «v44»))
               [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v3»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v45»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v3»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]])
                       (App Opapp [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)]; Var (Short «v12»)]));
                    (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v12»); Var (Short «v11»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v9»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v15»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v15»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v14»); Var (Short «v13»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v18»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v18»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v17»); Var (Short «v16»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Call_3»)))
                                [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v20»); Var (Short «v19»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v28»; Pvar «v27»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v28»); Var (Short «v27»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v26»); Var (Short «v25»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v32»; Pvar «v31»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Log Andalso
                       (App Opapp [App Opapp [Var (Short «bvi_tmc_pure_op»); Var (Short «v32»)]; Var (Short «v31»)])
                       (App Opapp [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)]; Var (Short «v31»)]));
                    (Pcon (SOME (Short «::»)) [Pvar «v30»; Pvar «v29»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v32»); Var (Short «v31»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v30»); Var (Short «v29»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                   [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v34»; Pvar «v33»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Letcall»)))
                                [Var (Short «v39»); Var (Short «v38»); Var (Short «v37»); Var (Short «v36»);
                                 Var (Short «v35»)]; Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v34»); Var (Short «v33»)]]))]);
                (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v42»],
                 Mat (Var (Short «v43»))
                   [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «::»)) [Pvar «v41»; Pvar «v40»],
                     Log Andalso
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v42»)];
                              Con (SOME (Short «[]»)) []]])
                       (App Opapp
                          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v45»)];
                           Con (SOME (Short «::»)) [Var (Short «v41»); Var (Short «v40»)]]))])])]))] «bvi_tmc_pure_exps» -/
def bvi_tmc_pure_exps_v : v :=
  Recclosure (merge_env from_bvlProg_env_110 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_pure_exps"), implode (lit "v45"),
        Fun (implode (lit "v46"))
          (Mat (Ident («namespace».Short (implode (lit "v46"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Mat (Ident («namespace».Short (implode (lit "v44"))))
                  [(Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                        [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v45")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_2")))))
                                        [Ident («namespace».Short (implode (lit "v3")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "If_3")))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v4")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v12")))])),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_2")))))
                                        [Ident («namespace».Short (implode (lit "v12"))),
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v9")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_3")))))
                        [Pvar (implode (lit "v15"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Raise_3")))))
                                        [Ident («namespace».Short (implode (lit "v15")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Tick_3")))))
                        [Pvar (implode (lit "v18"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tick_3")))))
                                        [Ident («namespace».Short (implode (lit "v18")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v17"))),
                                      Ident («namespace».Short (implode (lit "v16")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_3")))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                          Pvar (implode (lit "v21"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Call_3")))))
                                        [Ident («namespace».Short (implode (lit "v24"))),
                                          Ident («namespace».Short (implode (lit "v23"))),
                                          Ident («namespace».Short (implode (lit "v22"))),
                                          Ident («namespace».Short (implode (lit "v21")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v20"))),
                                      Ident («namespace».Short (implode (lit "v19")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Force_2")))))
                        [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Force_2")))))
                                        [Ident («namespace».Short (implode (lit "v28"))),
                                          Ident («namespace».Short (implode (lit "v27")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v26"))),
                                      Ident («namespace».Short (implode (lit "v25")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                        [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_op"))),
                                      Ident («namespace».Short (implode (lit "v32")))],
                                  Ident («namespace».Short (implode (lit "v31")))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Ident («namespace».Short (implode (lit "v31")))])),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Ident («namespace».Short (implode (lit "v32"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v30"))),
                                      Ident («namespace».Short (implode (lit "v29")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letcall")))))
                        [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                          Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Letcall")))))
                                        [Ident («namespace».Short (implode (lit "v39"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Ident («namespace».Short (implode (lit "v37"))),
                                          Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v34"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Return_2")))))
                        [Pvar (implode (lit "v42"))],
                      Mat (Ident («namespace».Short (implode (lit "v43"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                            Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Return_2")))))
                                        [Ident («namespace».Short (implode (lit "v42")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
                                      Ident («namespace».Short (implode (lit "v45")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v41"))),
                                      Ident («namespace».Short (implode (lit "v40")))]]))])])]))]
    (implode (lit "bvi_tmc_pure_exps"))

/- HOL4: from_bvlProg_env_111 = write «bvi_tmc_pure_exps» bvi_tmc_pure_exps_v from_bvlProg_env_110 -/
def from_bvlProg_env_111 : sem_env v :=
  write (implode (lit "bvi_tmc_pure_exps")) bvi_tmc_pure_exps_v from_bvlProg_env_110

/- HOL4: bvi_tmc_pure_exp_v =
  Closure (merge_env from_bvlProg_env_111 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp [Var (Short «bvi_tmc_pure_exps»); Var (Short «v2»)];
           Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]])) -/
def bvi_tmc_pure_exp_v : v :=
  Closure (merge_env from_bvlProg_env_111 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exps"))),
              Ident («namespace».Short (implode (lit "v2")))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: from_bvlProg_env_112 = write «bvi_tmc_pure_exp» bvi_tmc_pure_exp_v from_bvlProg_env_111 -/
def from_bvlProg_env_112 : sem_env v :=
  write (implode (lit "bvi_tmc_pure_exp")) bvi_tmc_pure_exp_v from_bvlProg_env_111

/- HOL4: from_bvlProg_env_113 =
  write_cons «Rcall» (2,TypeStamp «Rcall» 155 1)
    (write_cons «Callblock» (4,TypeStamp «Callblock» 155 0) from_bvlProg_env_112) -/
def from_bvlProg_env_113 : sem_env v :=
  write_cons (implode (lit "Rcall")) (2, TypeStamp (implode (lit "Rcall")) 155 1)
    (write_cons (implode (lit "Callblock")) (4, TypeStamp (implode (lit "Callblock")) 155 0) from_bvlProg_env_112)

/- HOL4: bvi_tmc_bind_v =
  Recclosure (merge_env from_bvlProg_env_113 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_bind»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v5»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat
               (App Opapp
                  [App Opapp [Var (Short «bvi_tmc_bind»); App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                   Var (Short «v3»)])
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])])]))]
    «bvi_tmc_bind» -/
def bvi_tmc_bind_v : v :=
  Recclosure (merge_env from_bvlProg_env_113 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_bind"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_bind"))),
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))]],
                      Ident («namespace».Short (implode (lit "v3")))])
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v1")))])])]))]
    (implode (lit "bvi_tmc_bind"))

/- HOL4: from_bvlProg_env_114 = write «bvi_tmc_bind» bvi_tmc_bind_v from_bvlProg_env_113 -/
def from_bvlProg_env_114 : sem_env v :=
  write (implode (lit "bvi_tmc_bind")) bvi_tmc_bind_v from_bvlProg_env_113

/- HOL4: bvi_tmc_call_to_cb_v =
  Closure (merge_env from_bvlProg_env_114 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Fun «v6»
       (Fun «v5»
          (Fun «v3»
             (Fun «v4»
                (If
                   (Log Andalso (App Equality [Var (Short «v5»); Con (SOME (Short «Some»)) [Var (Short «v7»)]])
                      (App Equality [Var (Short «v4»); Con (SOME (Short «None»)) []]))
                   (Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_bind»); Lit (IntLit 0)]; Var (Short «v3»)])
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Some»))
                          [Con NONE [Var (Short «v3»); Con (SOME (Short «Rcall»)) [Var (Short «v6»); Var (Short «v2»)]]])])
                   (Con (SOME (Short «None»)) [])))))) -/
def bvi_tmc_call_to_cb_v : v :=
  Closure (merge_env from_bvlProg_env_114 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v4"))
            (If
              (Log Andalso
                (App Equality
                  [Ident («namespace».Short (implode (lit "v5"))),
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v7")))]])
                (App Equality
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "None")))) []]))
              (Mat
                (App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "bvi_tmc_bind"))), Lit (IntLit (int_of_num 0))],
                    Ident («namespace».Short (implode (lit "v3")))])
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Con (some («namespace».Short (implode (lit "Rcall"))))
                              [Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v2")))]]])])
              (Con (some («namespace».Short (implode (lit "None")))) []))))))

/- HOL4: from_bvlProg_env_115 = write «bvi_tmc_call_to_cb» bvi_tmc_call_to_cb_v from_bvlProg_env_114 -/
def from_bvlProg_env_115 : sem_env v :=
  write (implode (lit "bvi_tmc_call_to_cb")) bvi_tmc_call_to_cb_v from_bvlProg_env_114

/- HOL4: bvi_tmc_dest_cons_v =
  Closure (merge_env from_bvlProg_env_115 (merge_env from_bviProg_env_21 init_env)) «v21»
    (Mat (Var (Short «v21»))
       [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v17»],
         Mat (Var (Short «v17»))
           [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v5»],Con (SOME (Short «Some»)) [Var (Short «v5»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v6»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v11»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v12»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v14»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v15»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v16»],Con (SOME (Short «None»)) [])]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v18»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v19»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v20»],Con (SOME (Short «None»)) [])]) -/
def bvi_tmc_dest_cons_v : v :=
  Closure (merge_env from_bvlProg_env_115 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v21"))
    (Mat (Ident («namespace».Short (implode (lit "v21"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pvar (implode (lit "v17"))],
          Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                  [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                  [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                  [Pvar (implode (lit "v9"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                  [Pvar (implode (lit "v10"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthblock")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                  [Pvar (implode (lit "v11"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckblock")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                  [Pvar (implode (lit "v12"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                  [Pvar (implode (lit "v13"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                  [Pvar (implode (lit "v14"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Polycompare")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                  [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equalconst")))))
                  [Pvar (implode (lit "v15"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                  [Pvar (implode (lit "v16"))],
                Con (some («namespace».Short (implode (lit "None")))) [])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pvar (implode (lit "v18"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pvar (implode (lit "v19"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_116 = write «bvi_tmc_dest_cons» bvi_tmc_dest_cons_v from_bvlProg_env_115 -/
def from_bvlProg_env_116 : sem_env v :=
  write (implode (lit "bvi_tmc_dest_cons")) bvi_tmc_dest_cons_v from_bvlProg_env_115

/- HOL4: bvi_tmc_shift_vars_v =
  Recclosure (merge_env from_bvlProg_env_116 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_shift_vars»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «bvi_tmc_shift_vars»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «bvi_tmc_shift_vars» -/
def bvi_tmc_shift_vars_v : v :=
  Recclosure (merge_env from_bvlProg_env_116 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_shift_vars"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tmc_shift_vars"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "bvi_tmc_shift_vars"))

/- HOL4: from_bvlProg_env_117 = write «bvi_tmc_shift_vars» bvi_tmc_shift_vars_v from_bvlProg_env_116 -/
def from_bvlProg_env_117 : sem_env v :=
  write (implode (lit "bvi_tmc_shift_vars")) bvi_tmc_shift_vars_v from_bvlProg_env_116

/- HOL4: bvi_tmc_shift_cb_v =
  Recclosure (merge_env from_bvlProg_env_117 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_shift_cb»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «Callblock»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»],
             Let (SOME «v3»)
               (App Opapp [App Opapp [Var (Short «bvi_tmc_shift_vars»); Var (Short «v10»)]; Var (Short «v6»)])
               (Let (SOME «v2»)
                  (App Opapp [App Opapp [Var (Short «bvi_tmc_shift_cb»); Var (Short «v10»)]; Var (Short «v5»)])
                  (Let (SOME «v1»)
                     (App Opapp [App Opapp [Var (Short «bvi_tmc_shift_vars»); Var (Short «v10»)]; Var (Short «v4»)])
                     (Con (SOME (Short «Callblock»))
                        [Var (Short «v7»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]))));
            (Pcon (SOME (Short «Rcall»)) [Pvar «v9»; Pvar «v8»],
             Con (SOME (Short «Rcall»))
               [Var (Short «v9»);
                App Opapp [App Opapp [Var (Short «bvi_tmc_shift_vars»); Var (Short «v10»)]; Var (Short «v8»)]])]))]
    «bvi_tmc_shift_cb» -/
def bvi_tmc_shift_cb_v : v :=
  Recclosure (merge_env from_bvlProg_env_117 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_shift_cb"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                    Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_shift_vars"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Let (some (implode (lit "v2")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tmc_shift_cb"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Let (some (implode (lit "v1")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvi_tmc_shift_vars"))),
                              Ident («namespace».Short (implode (lit "v10")))],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Con (some («namespace».Short (implode (lit "Callblock"))))
                        [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))])))),
              (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Rcall"))))
                  [Ident («namespace».Short (implode (lit "v9"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_tmc_shift_vars"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v8")))]])]))]
    (implode (lit "bvi_tmc_shift_cb"))

/- HOL4: from_bvlProg_env_118 = write «bvi_tmc_shift_cb» bvi_tmc_shift_cb_v from_bvlProg_env_117 -/
def from_bvlProg_env_118 : sem_env v :=
  write (implode (lit "bvi_tmc_shift_cb")) bvi_tmc_shift_cb_v from_bvlProg_env_117

/- HOL4: bvi_tmc_bvi_to_cb_aux_sing_v =
  Recclosure (merge_env from_bvlProg_env_118 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_bvi_to_cb_aux_sing»,«v34»,
      Fun «v35»
        (Fun «v36»
           (Fun «v37»
              (Mat (Con NONE [Var (Short «v36»); Var (Short «v37»)])
                 [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                   Mat (Var (Short «v32»))
                     [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «If_3»)))
                               [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                     [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v6»); Var (Short «v5»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v6»); Var (Short «v5»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v7»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v7»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v8»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v8»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                         [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «bvi_tmc_call_to_cb»); Var (Short «v35»)];
                                      Var (Short «v15»)]; Var (Short «v14»)]; Var (Short «v13»)]; Var (Short «v12»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                           Mat (Var (Short «v11»))
                             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                               Con (SOME (Short «Some»))
                                 [Con NONE
                                    [Var (Short «v10»);
                                     Con (SOME (Short «Inr»))
                                       [Con (SOME (Short «Callblock»))
                                          [Var (Short «v33»); Con (SOME (Short «[]»)) []; Var (Short «v9»);
                                           Con (SOME (Short «[]»)) []]]]])])]);
                      (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v17»; Pvar «v16»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v17»); Var (Short «v16»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Force_2»)))
                                     [Var (Short «v17»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v25»; Pvar «v24»],
                       Mat (App Opapp [Var (Short «bvi_tmc_dest_cons»); Var (Short «v25»)])
                         [(Pcon (SOME (Short «None»)) [],
                           If
                             (App Opapp
                                [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                                 Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v25»); Var (Short «v24»)]])
                             (Con (SOME (Short «Some»))
                                [Con NONE
                                   [Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                         [Var (Short «v25»); Var (Short «v24»)]; Con (SOME (Short «[]»)) []];
                                    Con (SOME (Short «Inl»))
                                      [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «None»)) []));
                          (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux»); Var (Short «v34»)];
                                       Var (Short «v35»)]; Var (Short «v23»)]; Var (Short «v24»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                               Mat (Var (Short «v22»))
                                 [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                   Mat (Var (Short «v20»))
                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v18»],
                                       If
                                         (App Opapp
                                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                                             Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                               [Var (Short «v25»); Var (Short «v24»)]])
                                         (Con (SOME (Short «Some»))
                                            [Con NONE
                                               [Con (SOME (Short «::»))
                                                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                     [Var (Short «v25»); Var (Short «v24»)]; Con (SOME (Short «[]»)) []];
                                                Con (SOME (Short «Inl»))
                                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                                         (Con (SOME (Short «None»)) []));
                                      (Pcon (SOME (Short «Inr»)) [Pvar «v19»],
                                       Con (SOME (Short «Some»))
                                         [Con NONE
                                            [Var (Short «v21»);
                                             Con (SOME (Short «Inr»))
                                               [Con (SOME (Short «Callblock»))
                                                  [Var (Short «v33»); Con (SOME (Short «[]»)) []; Var (Short «v19»);
                                                   Con (SOME (Short «[]»)) []]]]])])])])]);
                      (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                         [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Letcall»)))
                               [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»);
                                Var (Short «v26»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Letcall»)))
                                     [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»);
                                      Var (Short «v26»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v31»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v31»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v31»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []))])]))));
     («bvi_tmc_bvi_to_cb_aux»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Fun «v41»
              (Mat (Con NONE [Var (Short «v39»); Con NONE [Var (Short «v40»); Var (Short «v41»)]])
                 [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                   Mat (Var (Short «v36»))
                     [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                       Mat (Var (Short «v34»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con (SOME (Short «Some»))
                             [Con NONE
                                [Con (SOME (Short «[]»)) []; Con (SOME (Short «Inl»)) [Con (SOME (Short «[]»)) []]]]);
                          (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],
                           Mat (Var (Short «v32»))
                             [(Pcon (SOME (Short «[]»)) [],
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux_sing»); Var (Short «v38»)];
                                        Var (Short «v37»)]; Var (Short «v35»)]; Var (Short «v33»)]);
                              (Pcon (SOME (Short «::»)) [Pvar «v31»; Pvar «v30»],
                               Mat
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux»); Var (Short «v38»)];
                                           Var (Short «v37»)]; Var (Short «v35»)];
                                     Con (SOME (Short «::»)) [Var (Short «v31»); Var (Short «v30»)]])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v29»],
                                   Mat (Var (Short «v29»))
                                     [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                       Mat (Var (Short «v27»))
                                         [(Pcon (SOME (Short «Inl»)) [Pvar «v18»],
                                           Mat
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «bvi_tmc_bvi_to_cb_aux_sing»); Var (Short «v38»)];
                                                       Var (Short «v37»)]; Var (Short «v35»)]; Var (Short «v33»)])
                                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                              (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                                               Mat (Var (Short «v17»))
                                                 [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                                   Mat (Var (Short «v15»))
                                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v2»],
                                                       If
                                                         (App Opapp
                                                            [Var (Short «backend_common_small_enough_int»);
                                                             App (Arith Add IntT)
                                                               [App Opapp
                                                                  [Var (Long «List» (Short «length»)); Var (Short «v2»)];
                                                                App Opapp
                                                                  [Var (Long «List» (Short «length»));
                                                                   Var (Short «v18»)]]])
                                                         (Let (SOME «v1»)
                                                            (App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bvi_tmc_shift_vars»);
                                                                   App Opapp
                                                                     [Var (Long «List» (Short «length»));
                                                                      Var (Short «v16»)]]; Var (Short «v18»)])
                                                            (Con (SOME (Short «Some»))
                                                               [Con NONE
                                                                  [App ListAppend [Var (Short «v16»); Var (Short «v28»)];
                                                                   Con (SOME (Short «Inl»))
                                                                     [App ListAppend
                                                                        [Var (Short «v2»); Var (Short «v1»)]]]]))
                                                         (Con (SOME (Short «None»)) []));
                                                      (Pcon (SOME (Short «Inr»)) [Pvar «v14»],
                                                       Mat (Var (Short «v14»))
                                                         [(Pcon (SOME (Short «Callblock»))
                                                             [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                                                           Mat (Var (Short «v10»))
                                                             [(Pcon (SOME (Short «[]»)) [],
                                                               Mat (Var (Short «v8»))
                                                                 [(Pcon (SOME (Short «[]»)) [],
                                                                   Let (SOME «v3»)
                                                                     (App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «bvi_tmc_shift_vars»);
                                                                            App Opapp
                                                                              [Var (Long «List» (Short «length»));
                                                                               Var (Short «v16»)]]; Var (Short «v18»)])
                                                                     (Con (SOME (Short «Some»))
                                                                        [Con NONE
                                                                           [App ListAppend
                                                                              [Var (Short «v16»); Var (Short «v28»)];
                                                                            Con (SOME (Short «Inr»))
                                                                              [Con (SOME (Short «Callblock»))
                                                                                 [Var (Short «v35»);
                                                                                  Con (SOME (Short «[]»)) [];
                                                                                  Var (Short «v9»); Var (Short «v3»)]]]]));
                                                                  (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                                                   Con (SOME (Short «None»)) [])]);
                                                              (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                                                               Con (SOME (Short «None»)) [])]);
                                                          (Pcon (SOME (Short «Rcall»)) [Pvar «v13»; Pvar «v12»],
                                                           Con (SOME (Short «None»)) [])])])])]);
                                          (Pcon (SOME (Short «Inr»)) [Pvar «v26»],
                                           Mat
                                             (App Opapp
                                                [App Opapp [Var (Short «bvi_tmc_shift_cb»); Lit (IntLit 1)];
                                                 Var (Short «v26»)])
                                             [(Pcon (SOME (Short «Callblock»))
                                                 [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                                               Let (SOME «v19»)
                                                 (Con (SOME (Short «Callblock»))
                                                    [Var (Short «v23»);
                                                     Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v22»)];
                                                     Var (Short «v21»); Var (Short «v20»)])
                                                 (Con (SOME (Short «Some»))
                                                    [Con NONE
                                                       [Con (SOME (Short «::»)) [Var (Short «v33»); Var (Short «v28»)];
                                                        Con (SOME (Short «Inr»)) [Var (Short «v19»)]]]));
                                              (Pcon (SOME (Short «Rcall»)) [Pvar «v25»; Pvar «v24»],
                                               Con (SOME (Short «None»)) [])])])])])])])])]))))]
    «bvi_tmc_bvi_to_cb_aux_sing» -/
def bvi_tmc_bvi_to_cb_aux_sing_v : v :=
  Recclosure (merge_env from_bvlProg_env_118 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_bvi_to_cb_aux_sing"), implode (lit "v34"),
        Fun (implode (lit "v35"))
          (Fun (implode (lit "v36"))
            (Fun (implode (lit "v37"))
              (Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v36"))), Ident («namespace».Short (implode (lit "v37")))])
                [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                    Mat (Ident («namespace».Short (implode (lit "v32"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Pvar (implode (lit "v1"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Ident («namespace».Short (implode (lit "v1")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Ident («namespace».Short (implode (lit "v1")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_3")))))
                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_3")))))
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_3")))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v3"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_2")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_2")))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_2")))))
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_3")))))
                            [Pvar (implode (lit "v7"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_3")))))
                                  [Ident («namespace».Short (implode (lit "v7")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Raise_3")))))
                                          [Ident («namespace».Short (implode (lit "v7")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_3")))))
                            [Pvar (implode (lit "v8"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_3")))))
                                  [Ident («namespace».Short (implode (lit "v8")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Tick_3")))))
                                          [Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_3")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                              Pvar (implode (lit "v12"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tmc_call_to_cb"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Ident («namespace».Short (implode (lit "v14")))],
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v12")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                                Mat (Ident («namespace».Short (implode (lit "v11"))))
                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                [Con (some («namespace».Short (implode (lit "Callblock"))))
                                                    [Ident («namespace».Short (implode (lit "v33"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Ident («namespace».Short (implode (lit "v9"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force_2")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Force_2")))))
                                  [Ident («namespace».Short (implode (lit "v17"))),
                                    Ident («namespace».Short (implode (lit "v16")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Force_2")))))
                                          [Ident («namespace».Short (implode (lit "v17"))),
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                          Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tmc_dest_cons"))),
                                Ident («namespace».Short (implode (lit "v25")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                If
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                          Ident («namespace».Short (implode (lit "v34")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Ident («namespace».Short (implode (lit "v25"))),
                                          Ident («namespace».Short (implode (lit "v24")))]])
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                  Ident («namespace».Short (implode (lit "v24")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb_aux"))),
                                                  Ident («namespace».Short (implode (lit "v34")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v23")))],
                                      Ident («namespace».Short (implode (lit "v24")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v22"))],
                                      Mat (Ident («namespace».Short (implode (lit "v22"))))
                                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "v18"))],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                                            Ident («namespace».Short (implode (lit "v34")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_1")))))
                                                          [Ident («namespace».Short (implode (lit "v25"))),
                                                            Ident («namespace».Short (implode (lit "v24")))]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_1")))))
                                                                  [Ident («namespace».Short (implode (lit "v25"))),
                                                                    Ident («namespace».Short (implode (lit "v24")))],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Con (some («namespace».Short (implode (lit "Inl"))))
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "v19"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v21"))),
                                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [Con (some («namespace».Short (implode (lit "Callblock"))))
                                                                [Ident («namespace».Short (implode (lit "v33"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v19"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]])])])])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letcall")))))
                            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                              Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letcall")))))
                                  [Ident («namespace».Short (implode (lit "v30"))),
                                    Ident («namespace».Short (implode (lit "v29"))),
                                    Ident («namespace».Short (implode (lit "v28"))),
                                    Ident («namespace».Short (implode (lit "v27"))),
                                    Ident («namespace».Short (implode (lit "v26")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Letcall")))))
                                          [Ident («namespace».Short (implode (lit "v30"))),
                                            Ident («namespace».Short (implode (lit "v29"))),
                                            Ident («namespace».Short (implode (lit "v28"))),
                                            Ident («namespace».Short (implode (lit "v27"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Return_2")))))
                            [Pvar (implode (lit "v31"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Return_2")))))
                                  [Ident («namespace».Short (implode (lit "v31")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Return_2")))))
                                          [Ident («namespace».Short (implode (lit "v31")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) []))])])))),
      (implode (lit "bvi_tmc_bvi_to_cb_aux"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Fun (implode (lit "v41"))
              (Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v39"))),
                    Con none
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Ident («namespace».Short (implode (lit "v41")))]])
                [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                    Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                          Mat (Ident («namespace».Short (implode (lit "v34"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Inl"))))
                                          [Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                Mat (Ident («namespace».Short (implode (lit "v32"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "bvi_tmc_bvi_to_cb_aux_sing"))),
                                                      Ident («namespace».Short (implode (lit "v38")))],
                                                  Ident («namespace».Short (implode (lit "v37")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v33")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb_aux"))),
                                                        Ident («namespace».Short (implode (lit "v38")))],
                                                    Ident («namespace».Short (implode (lit "v37")))],
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                Ident («namespace».Short (implode (lit "v30")))]])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v29"))],
                                            Mat (Ident («namespace».Short (implode (lit "v29"))))
                                              [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                          [Pvar (implode (lit "v18"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "bvi_tmc_bvi_to_cb_aux_sing"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v38")))],
                                                                      Ident («namespace».Short (implode (lit "v37")))],
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Ident («namespace».Short (implode (lit "v33")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v17"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v16")),
                                                                        Pvar (implode (lit "v15"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v15"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inl"))))
                                                                            [Pvar (implode (lit "v2"))],
                                                                          If
                                                                            (App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "backend_common_small_enough_int"))),
                                                                                App (Arith ast.Add IntT)
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "length")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "length")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v18")))]]])
                                                                            (Let (some (implode (lit "v1")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "bvi_tmc_shift_vars"))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode (lit "List"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "length")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v16")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v18")))])
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con none
                                                                                    [App ListAppend
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v16"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v28")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inl"))))
                                                                                        [App ListAppend
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v2"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v1")))]]]]))
                                                                            (Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [])),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inr"))))
                                                                            [Pvar (implode (lit "v14"))],
                                                                          Mat
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v14"))))
                                                                            [(Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Callblock"))))
                                                                                  [Pvar (implode (lit "v11")),
                                                                                    Pvar (implode (lit "v10")),
                                                                                    Pvar (implode (lit "v9")),
                                                                                    Pvar (implode (lit "v8"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        [],
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v8"))))
                                                                                        [(Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              [],
                                                                                            Let
                                                                                              (some
                                                                                                (implode (lit "v3")))
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "bvi_tmc_shift_vars"))),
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
                                                                                                                  "v16")))]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v18")))])
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con none
                                                                                                    [App ListAppend
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v16"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v28")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Inr"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Callblock"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v35"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                [],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v9"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))]]]])),
                                                                                          (Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Pvar
                                                                                                  (implode (lit "v5")),
                                                                                                Pvar
                                                                                                  (implode (lit "v4"))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "None"))))
                                                                                              [])]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Pvar (implode (lit "v7")),
                                                                                          Pvar (implode (lit "v6"))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "None"))))
                                                                                        [])]),
                                                                              (Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Rcall"))))
                                                                                  [Pvar (implode (lit "v13")),
                                                                                    Pvar (implode (lit "v12"))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "None"))))
                                                                                  [])])])])]),
                                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                          [Pvar (implode (lit "v26"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvi_tmc_shift_cb"))),
                                                                  Lit (IntLit (int_of_num 1))],
                                                              Ident («namespace».Short (implode (lit "v26")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                                                                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                                                  Pvar (implode (lit "v21")),
                                                                  Pvar (implode (lit "v20"))],
                                                              Let (some (implode (lit "v19")))
                                                                (Con
                                                                  (some («namespace».Short (implode (lit "Callblock"))))
                                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v22")))],
                                                                    Ident («namespace».Short (implode (lit "v21"))),
                                                                    Ident («namespace».Short (implode (lit "v20")))])
                                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v33"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v28")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inr"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v19")))]]])),
                                                            (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                                                                [Pvar (implode (lit "v25")),
                                                                  Pvar (implode (lit "v24"))],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                [])])])])])])])])]))))]
    (implode (lit "bvi_tmc_bvi_to_cb_aux_sing"))

/- HOL4: bvi_tmc_bvi_to_cb_aux_v =
  Recclosure (merge_env from_bvlProg_env_118 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_bvi_to_cb_aux_sing»,«v34»,
      Fun «v35»
        (Fun «v36»
           (Fun «v37»
              (Mat (Con NONE [Var (Short «v36»); Var (Short «v37»)])
                 [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                   Mat (Var (Short «v32»))
                     [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_2»))) [Var (Short «v1»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «If_3»)))
                               [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «If_3»)))
                                     [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v6»); Var (Short «v5»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v6»); Var (Short «v5»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v7»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v7»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v8»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v8»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                         [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «bvi_tmc_call_to_cb»); Var (Short «v35»)];
                                      Var (Short «v15»)]; Var (Short «v14»)]; Var (Short «v13»)]; Var (Short «v12»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                           Mat (Var (Short «v11»))
                             [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                               Con (SOME (Short «Some»))
                                 [Con NONE
                                    [Var (Short «v10»);
                                     Con (SOME (Short «Inr»))
                                       [Con (SOME (Short «Callblock»))
                                          [Var (Short «v33»); Con (SOME (Short «[]»)) []; Var (Short «v9»);
                                           Con (SOME (Short «[]»)) []]]]])])]);
                      (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v17»; Pvar «v16»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v17»); Var (Short «v16»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Force_2»)))
                                     [Var (Short «v17»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v25»; Pvar «v24»],
                       Mat (App Opapp [Var (Short «bvi_tmc_dest_cons»); Var (Short «v25»)])
                         [(Pcon (SOME (Short «None»)) [],
                           If
                             (App Opapp
                                [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                                 Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v25»); Var (Short «v24»)]])
                             (Con (SOME (Short «Some»))
                                [Con NONE
                                   [Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                         [Var (Short «v25»); Var (Short «v24»)]; Con (SOME (Short «[]»)) []];
                                    Con (SOME (Short «Inl»))
                                      [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «None»)) []));
                          (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux»); Var (Short «v34»)];
                                       Var (Short «v35»)]; Var (Short «v23»)]; Var (Short «v24»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v22»],
                               Mat (Var (Short «v22»))
                                 [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                   Mat (Var (Short «v20»))
                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v18»],
                                       If
                                         (App Opapp
                                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                                             Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                               [Var (Short «v25»); Var (Short «v24»)]])
                                         (Con (SOME (Short «Some»))
                                            [Con NONE
                                               [Con (SOME (Short «::»))
                                                  [Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                                     [Var (Short «v25»); Var (Short «v24»)]; Con (SOME (Short «[]»)) []];
                                                Con (SOME (Short «Inl»))
                                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                                         (Con (SOME (Short «None»)) []));
                                      (Pcon (SOME (Short «Inr»)) [Pvar «v19»],
                                       Con (SOME (Short «Some»))
                                         [Con NONE
                                            [Var (Short «v21»);
                                             Con (SOME (Short «Inr»))
                                               [Con (SOME (Short «Callblock»))
                                                  [Var (Short «v33»); Con (SOME (Short «[]»)) []; Var (Short «v19»);
                                                   Con (SOME (Short «[]»)) []]]]])])])])]);
                      (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                         [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Letcall»)))
                               [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»);
                                Var (Short «v26»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Letcall»)))
                                     [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»);
                                      Var (Short «v26»)]; Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []));
                      (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v31»],
                       If
                         (App Opapp
                            [App Opapp [Var (Short «bvi_tmc_pure_exp»); Var (Short «v34»)];
                             Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v31»)]])
                         (Con (SOME (Short «Some»))
                            [Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v31»)];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Short «::»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «None»)) []))])]))));
     («bvi_tmc_bvi_to_cb_aux»,«v38»,
      Fun «v39»
        (Fun «v40»
           (Fun «v41»
              (Mat (Con NONE [Var (Short «v39»); Con NONE [Var (Short «v40»); Var (Short «v41»)]])
                 [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                   Mat (Var (Short «v36»))
                     [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                       Mat (Var (Short «v34»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con (SOME (Short «Some»))
                             [Con NONE
                                [Con (SOME (Short «[]»)) []; Con (SOME (Short «Inl»)) [Con (SOME (Short «[]»)) []]]]);
                          (Pcon (SOME (Short «::»)) [Pvar «v33»; Pvar «v32»],
                           Mat (Var (Short «v32»))
                             [(Pcon (SOME (Short «[]»)) [],
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux_sing»); Var (Short «v38»)];
                                        Var (Short «v37»)]; Var (Short «v35»)]; Var (Short «v33»)]);
                              (Pcon (SOME (Short «::»)) [Pvar «v31»; Pvar «v30»],
                               Mat
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «bvi_tmc_bvi_to_cb_aux»); Var (Short «v38»)];
                                           Var (Short «v37»)]; Var (Short «v35»)];
                                     Con (SOME (Short «::»)) [Var (Short «v31»); Var (Short «v30»)]])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v29»],
                                   Mat (Var (Short «v29»))
                                     [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                                       Mat (Var (Short «v27»))
                                         [(Pcon (SOME (Short «Inl»)) [Pvar «v18»],
                                           Mat
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «bvi_tmc_bvi_to_cb_aux_sing»); Var (Short «v38»)];
                                                       Var (Short «v37»)]; Var (Short «v35»)]; Var (Short «v33»)])
                                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                              (Pcon (SOME (Short «Some»)) [Pvar «v17»],
                                               Mat (Var (Short «v17»))
                                                 [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                                   Mat (Var (Short «v15»))
                                                     [(Pcon (SOME (Short «Inl»)) [Pvar «v2»],
                                                       If
                                                         (App Opapp
                                                            [Var (Short «backend_common_small_enough_int»);
                                                             App (Arith Add IntT)
                                                               [App Opapp
                                                                  [Var (Long «List» (Short «length»)); Var (Short «v2»)];
                                                                App Opapp
                                                                  [Var (Long «List» (Short «length»));
                                                                   Var (Short «v18»)]]])
                                                         (Let (SOME «v1»)
                                                            (App Opapp
                                                               [App Opapp
                                                                  [Var (Short «bvi_tmc_shift_vars»);
                                                                   App Opapp
                                                                     [Var (Long «List» (Short «length»));
                                                                      Var (Short «v16»)]]; Var (Short «v18»)])
                                                            (Con (SOME (Short «Some»))
                                                               [Con NONE
                                                                  [App ListAppend [Var (Short «v16»); Var (Short «v28»)];
                                                                   Con (SOME (Short «Inl»))
                                                                     [App ListAppend
                                                                        [Var (Short «v2»); Var (Short «v1»)]]]]))
                                                         (Con (SOME (Short «None»)) []));
                                                      (Pcon (SOME (Short «Inr»)) [Pvar «v14»],
                                                       Mat (Var (Short «v14»))
                                                         [(Pcon (SOME (Short «Callblock»))
                                                             [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                                                           Mat (Var (Short «v10»))
                                                             [(Pcon (SOME (Short «[]»)) [],
                                                               Mat (Var (Short «v8»))
                                                                 [(Pcon (SOME (Short «[]»)) [],
                                                                   Let (SOME «v3»)
                                                                     (App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «bvi_tmc_shift_vars»);
                                                                            App Opapp
                                                                              [Var (Long «List» (Short «length»));
                                                                               Var (Short «v16»)]]; Var (Short «v18»)])
                                                                     (Con (SOME (Short «Some»))
                                                                        [Con NONE
                                                                           [App ListAppend
                                                                              [Var (Short «v16»); Var (Short «v28»)];
                                                                            Con (SOME (Short «Inr»))
                                                                              [Con (SOME (Short «Callblock»))
                                                                                 [Var (Short «v35»);
                                                                                  Con (SOME (Short «[]»)) [];
                                                                                  Var (Short «v9»); Var (Short «v3»)]]]]));
                                                                  (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                                                   Con (SOME (Short «None»)) [])]);
                                                              (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                                                               Con (SOME (Short «None»)) [])]);
                                                          (Pcon (SOME (Short «Rcall»)) [Pvar «v13»; Pvar «v12»],
                                                           Con (SOME (Short «None»)) [])])])])]);
                                          (Pcon (SOME (Short «Inr»)) [Pvar «v26»],
                                           Mat
                                             (App Opapp
                                                [App Opapp [Var (Short «bvi_tmc_shift_cb»); Lit (IntLit 1)];
                                                 Var (Short «v26»)])
                                             [(Pcon (SOME (Short «Callblock»))
                                                 [Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
                                               Let (SOME «v19»)
                                                 (Con (SOME (Short «Callblock»))
                                                    [Var (Short «v23»);
                                                     Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v22»)];
                                                     Var (Short «v21»); Var (Short «v20»)])
                                                 (Con (SOME (Short «Some»))
                                                    [Con NONE
                                                       [Con (SOME (Short «::»)) [Var (Short «v33»); Var (Short «v28»)];
                                                        Con (SOME (Short «Inr»)) [Var (Short «v19»)]]]));
                                              (Pcon (SOME (Short «Rcall»)) [Pvar «v25»; Pvar «v24»],
                                               Con (SOME (Short «None»)) [])])])])])])])])]))))] «bvi_tmc_bvi_to_cb_aux» -/
def bvi_tmc_bvi_to_cb_aux_v : v :=
  Recclosure (merge_env from_bvlProg_env_118 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_bvi_to_cb_aux_sing"), implode (lit "v34"),
        Fun (implode (lit "v35"))
          (Fun (implode (lit "v36"))
            (Fun (implode (lit "v37"))
              (Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v36"))), Ident («namespace».Short (implode (lit "v37")))])
                [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                    Mat (Ident («namespace».Short (implode (lit "v32"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_2")))))
                            [Pvar (implode (lit "v1"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_2")))))
                                  [Ident («namespace».Short (implode (lit "v1")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_2")))))
                                          [Ident («namespace».Short (implode (lit "v1")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_3")))))
                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_3")))))
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_3")))))
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v3"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_2")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_2")))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_2")))))
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v5")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_3")))))
                            [Pvar (implode (lit "v7"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_3")))))
                                  [Ident («namespace».Short (implode (lit "v7")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Raise_3")))))
                                          [Ident («namespace».Short (implode (lit "v7")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_3")))))
                            [Pvar (implode (lit "v8"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_3")))))
                                  [Ident («namespace».Short (implode (lit "v8")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Tick_3")))))
                                          [Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_3")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                              Pvar (implode (lit "v12"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_tmc_call_to_cb"))),
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Ident («namespace».Short (implode (lit "v15")))],
                                        Ident («namespace».Short (implode (lit "v14")))],
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v12")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                                Mat (Ident («namespace».Short (implode (lit "v11"))))
                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "Inr"))))
                                                [Con (some («namespace».Short (implode (lit "Callblock"))))
                                                    [Ident («namespace».Short (implode (lit "v33"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Ident («namespace».Short (implode (lit "v9"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force_2")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Force_2")))))
                                  [Ident («namespace».Short (implode (lit "v17"))),
                                    Ident («namespace».Short (implode (lit "v16")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Force_2")))))
                                          [Ident («namespace».Short (implode (lit "v17"))),
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_1")))))
                            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                          Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_tmc_dest_cons"))),
                                Ident («namespace».Short (implode (lit "v25")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                If
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                          Ident («namespace».Short (implode (lit "v34")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_1")))))
                                        [Ident («namespace».Short (implode (lit "v25"))),
                                          Ident («namespace».Short (implode (lit "v24")))]])
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_1")))))
                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                  Ident («namespace».Short (implode (lit "v24")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb_aux"))),
                                                  Ident («namespace».Short (implode (lit "v34")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v23")))],
                                      Ident («namespace».Short (implode (lit "v24")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v22"))],
                                      Mat (Ident («namespace».Short (implode (lit "v22"))))
                                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                            Mat (Ident («namespace».Short (implode (lit "v20"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                    [Pvar (implode (lit "v18"))],
                                                  If
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                                            Ident («namespace».Short (implode (lit "v34")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_1")))))
                                                          [Ident («namespace».Short (implode (lit "v25"))),
                                                            Ident («namespace».Short (implode (lit "v24")))]])
                                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_1")))))
                                                                  [Ident («namespace».Short (implode (lit "v25"))),
                                                                    Ident («namespace».Short (implode (lit "v24")))],
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Con (some («namespace».Short (implode (lit "Inl"))))
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])
                                                    (Con (some («namespace».Short (implode (lit "None")))) [])),
                                                (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                    [Pvar (implode (lit "v19"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v21"))),
                                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [Con (some («namespace».Short (implode (lit "Callblock"))))
                                                                [Ident («namespace».Short (implode (lit "v33"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    [],
                                                                  Ident («namespace».Short (implode (lit "v19"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]])])])])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letcall")))))
                            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                              Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letcall")))))
                                  [Ident («namespace».Short (implode (lit "v30"))),
                                    Ident («namespace».Short (implode (lit "v29"))),
                                    Ident («namespace».Short (implode (lit "v28"))),
                                    Ident («namespace».Short (implode (lit "v27"))),
                                    Ident («namespace».Short (implode (lit "v26")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Letcall")))))
                                          [Ident («namespace».Short (implode (lit "v30"))),
                                            Ident («namespace».Short (implode (lit "v29"))),
                                            Ident («namespace».Short (implode (lit "v28"))),
                                            Ident («namespace».Short (implode (lit "v27"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Return_2")))))
                            [Pvar (implode (lit "v31"))],
                          If
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvi_tmc_pure_exp"))),
                                    Ident («namespace».Short (implode (lit "v34")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Return_2")))))
                                  [Ident («namespace».Short (implode (lit "v31")))]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Return_2")))))
                                          [Ident («namespace».Short (implode (lit "v31")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "Inl"))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) []))])])))),
      (implode (lit "bvi_tmc_bvi_to_cb_aux"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Fun (implode (lit "v40"))
            (Fun (implode (lit "v41"))
              (Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v39"))),
                    Con none
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Ident («namespace».Short (implode (lit "v41")))]])
                [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                    Mat (Ident («namespace».Short (implode (lit "v36"))))
                      [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                          Mat (Ident («namespace».Short (implode (lit "v34"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Inl"))))
                                          [Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                Mat (Ident («namespace».Short (implode (lit "v32"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "bvi_tmc_bvi_to_cb_aux_sing"))),
                                                      Ident («namespace».Short (implode (lit "v38")))],
                                                  Ident («namespace».Short (implode (lit "v37")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v33")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvi_tmc_bvi_to_cb_aux"))),
                                                        Ident («namespace».Short (implode (lit "v38")))],
                                                    Ident («namespace».Short (implode (lit "v37")))],
                                                Ident («namespace».Short (implode (lit "v35")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                Ident («namespace».Short (implode (lit "v30")))]])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v29"))],
                                            Mat (Ident («namespace».Short (implode (lit "v29"))))
                                              [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v27"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "Inl"))))
                                                          [Pvar (implode (lit "v18"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "bvi_tmc_bvi_to_cb_aux_sing"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v38")))],
                                                                      Ident («namespace».Short (implode (lit "v37")))],
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Ident («namespace».Short (implode (lit "v33")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v17"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v17"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v16")),
                                                                        Pvar (implode (lit "v15"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v15"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inl"))))
                                                                            [Pvar (implode (lit "v2"))],
                                                                          If
                                                                            (App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "backend_common_small_enough_int"))),
                                                                                App (Arith ast.Add IntT)
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "length")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "length")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v18")))]]])
                                                                            (Let (some (implode (lit "v1")))
                                                                              (App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "bvi_tmc_shift_vars"))),
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Long
                                                                                              (implode (lit "List"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "length")))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v16")))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v18")))])
                                                                              (Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Con none
                                                                                    [App ListAppend
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v16"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v28")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inl"))))
                                                                                        [App ListAppend
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v2"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v1")))]]]]))
                                                                            (Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "None"))))
                                                                              [])),
                                                                        (Pcon
                                                                            (some
                                                                              («namespace».Short (implode (lit "Inr"))))
                                                                            [Pvar (implode (lit "v14"))],
                                                                          Mat
                                                                            (Ident
                                                                              («namespace».Short (implode (lit "v14"))))
                                                                            [(Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Callblock"))))
                                                                                  [Pvar (implode (lit "v11")),
                                                                                    Pvar (implode (lit "v10")),
                                                                                    Pvar (implode (lit "v9")),
                                                                                    Pvar (implode (lit "v8"))],
                                                                                Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10"))))
                                                                                  [(Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        [],
                                                                                      Mat
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v8"))))
                                                                                        [(Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              [],
                                                                                            Let
                                                                                              (some
                                                                                                (implode (lit "v3")))
                                                                                              (App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "bvi_tmc_shift_vars"))),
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
                                                                                                                  "v16")))]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v18")))])
                                                                                              (Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Some"))))
                                                                                                [Con none
                                                                                                    [App ListAppend
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v16"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v28")))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Inr"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Callblock"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v35"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                [],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v9"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))]]]])),
                                                                                          (Pcon
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Pvar
                                                                                                  (implode (lit "v5")),
                                                                                                Pvar
                                                                                                  (implode (lit "v4"))],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "None"))))
                                                                                              [])]),
                                                                                    (Pcon
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Pvar (implode (lit "v7")),
                                                                                          Pvar (implode (lit "v6"))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "None"))))
                                                                                        [])]),
                                                                              (Pcon
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Rcall"))))
                                                                                  [Pvar (implode (lit "v13")),
                                                                                    Pvar (implode (lit "v12"))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "None"))))
                                                                                  [])])])])]),
                                                      (Pcon (some («namespace».Short (implode (lit "Inr"))))
                                                          [Pvar (implode (lit "v26"))],
                                                        Mat
                                                          (App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvi_tmc_shift_cb"))),
                                                                  Lit (IntLit (int_of_num 1))],
                                                              Ident («namespace».Short (implode (lit "v26")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "Callblock"))))
                                                                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                                                  Pvar (implode (lit "v21")),
                                                                  Pvar (implode (lit "v20"))],
                                                              Let (some (implode (lit "v19")))
                                                                (Con
                                                                  (some («namespace».Short (implode (lit "Callblock"))))
                                                                  [Ident («namespace».Short (implode (lit "v23"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v22")))],
                                                                    Ident («namespace».Short (implode (lit "v21"))),
                                                                    Ident («namespace».Short (implode (lit "v20")))])
                                                                (Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v33"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v28")))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Inr"))))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v19")))]]])),
                                                            (Pcon (some («namespace».Short (implode (lit "Rcall"))))
                                                                [Pvar (implode (lit "v25")),
                                                                  Pvar (implode (lit "v24"))],
                                                              Con (some («namespace».Short (implode (lit "None"))))
                                                                [])])])])])])])])]))))]
    (implode (lit "bvi_tmc_bvi_to_cb_aux"))

/- HOL4: from_bvlProg_env_119 =
  write «bvi_tmc_bvi_to_cb_aux_sing» bvi_tmc_bvi_to_cb_aux_sing_v
    (write «bvi_tmc_bvi_to_cb_aux» bvi_tmc_bvi_to_cb_aux_v from_bvlProg_env_118) -/
def from_bvlProg_env_119 : sem_env v :=
  write (implode (lit "bvi_tmc_bvi_to_cb_aux_sing")) bvi_tmc_bvi_to_cb_aux_sing_v
    (write (implode (lit "bvi_tmc_bvi_to_cb_aux")) bvi_tmc_bvi_to_cb_aux_v from_bvlProg_env_118)

/- HOL4: bvi_tmc_subst_v =
  Recclosure (merge_env from_bvlProg_env_119 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_subst»,«v27»,
      Fun «v28»
        (Mat (Var (Short «v28»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v2»],
             Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v2»)]; Var (Short «v27»)])
               [(Pcon (SOME (Short «None»)) [],
                 Con (SOME (Short «Some»))
                   [Con NONE
                      [Con (SOME (Long «explorerProg» (Short «Var_2»)))
                         [App (Arith Sub IntT)
                            [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v27»)]]];
                       Con (SOME (Short «[]»)) []]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 Con (SOME (Short «Some»))
                   [Con NONE [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])]);
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v20»; Pvar «v19»],
             Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_substs»); Var (Short «v27»)]; Var (Short «v19»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                 Mat (Var (Short «v18»))
                   [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                     Con (SOME (Short «Some»))
                       [Con NONE
                          [Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v20»); Var (Short «v17»)];
                           Var (Short «v16»)]])])]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v26»],Con (SOME (Short «None»)) [])]));
     («bvi_tmc_substs»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Some»)) [Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_subst»); Var (Short «v10»)]; Var (Short «v8»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                 Mat (Var (Short «v6»))
                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                     Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_substs»); Var (Short «v10»)]; Var (Short «v7»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                         Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con (SOME (Short «Some»))
                               [Con NONE
                                  [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)];
                                   App ListAppend [Var (Short «v4»); Var (Short «v1»)]]])])])])])]))] «bvi_tmc_subst» -/
def bvi_tmc_subst_v : v :=
  Recclosure (merge_env from_bvlProg_env_119 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_subst"), implode (lit "v27"),
        Fun (implode (lit "v28"))
          (Mat (Ident («namespace».Short (implode (lit "v28"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_oel_3"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v27")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v27")))]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v9"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                    Pvar (implode (lit "v10"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_substs"))),
                          Ident («namespace».Short (implode (lit "v27")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v18"))],
                      Mat (Ident («namespace».Short (implode (lit "v18"))))
                        [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Ident («namespace».Short (implode (lit "v20"))),
                                        Ident («namespace».Short (implode (lit "v17")))],
                                    Ident («namespace».Short (implode (lit "v16")))]])])]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23")),
                    Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v26"))],
                Con (some («namespace».Short (implode (lit "None")))) [])])),
      (implode (lit "bvi_tmc_substs"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_subst"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_substs"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v7")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                App ListAppend
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]])])])])])]))]
    (implode (lit "bvi_tmc_subst"))

/- HOL4: bvi_tmc_substs_v =
  Recclosure (merge_env from_bvlProg_env_119 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_tmc_subst»,«v27»,
      Fun «v28»
        (Mat (Var (Short «v28»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v2»],
             Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v2»)]; Var (Short «v27»)])
               [(Pcon (SOME (Short «None»)) [],
                 Con (SOME (Short «Some»))
                   [Con NONE
                      [Con (SOME (Long «explorerProg» (Short «Var_2»)))
                         [App (Arith Sub IntT)
                            [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v27»)]]];
                       Con (SOME (Short «[]»)) []]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 Con (SOME (Short «Some»))
                   [Con NONE [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])]);
            (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v20»; Pvar «v19»],
             Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_substs»); Var (Short «v27»)]; Var (Short «v19»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                 Mat (Var (Short «v18»))
                   [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                     Con (SOME (Short «Some»))
                       [Con NONE
                          [Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v20»); Var (Short «v17»)];
                           Var (Short «v16»)]])])]);
            (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
               [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v26»],Con (SOME (Short «None»)) [])]));
     («bvi_tmc_substs»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],
             Con (SOME (Short «Some»)) [Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_subst»); Var (Short «v10»)]; Var (Short «v8»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                 Mat (Var (Short «v6»))
                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                     Mat (App Opapp [App Opapp [Var (Short «bvi_tmc_substs»); Var (Short «v10»)]; Var (Short «v7»)])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                         Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con (SOME (Short «Some»))
                               [Con NONE
                                  [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)];
                                   App ListAppend [Var (Short «v4»); Var (Short «v1»)]]])])])])])]))] «bvi_tmc_substs» -/
def bvi_tmc_substs_v : v :=
  Recclosure (merge_env from_bvlProg_env_119 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_tmc_subst"), implode (lit "v27"),
        Fun (implode (lit "v28"))
          (Mat (Ident («namespace».Short (implode (lit "v28"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_oel_3"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v27")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_2")))))
                                [App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v27")))]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
                  [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
                  [Pvar (implode (lit "v9"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                    Pvar (implode (lit "v10"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_substs"))),
                          Ident («namespace».Short (implode (lit "v27")))],
                      Ident («namespace».Short (implode (lit "v19")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v18"))],
                      Mat (Ident («namespace».Short (implode (lit "v18"))))
                        [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_1")))))
                                      [Ident («namespace».Short (implode (lit "v20"))),
                                        Ident («namespace».Short (implode (lit "v17")))],
                                    Ident («namespace».Short (implode (lit "v16")))]])])]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23")),
                    Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
                  [Pvar (implode (lit "v26"))],
                Con (some («namespace».Short (implode (lit "None")))) [])])),
      (implode (lit "bvi_tmc_substs"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_tmc_subst"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_tmc_substs"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v7")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                App ListAppend
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]])])])])])]))]
    (implode (lit "bvi_tmc_substs"))

/- HOL4: from_bvlProg_env_120 =
  write «bvi_tmc_subst» bvi_tmc_subst_v (write «bvi_tmc_substs» bvi_tmc_substs_v from_bvlProg_env_119) -/
def from_bvlProg_env_120 : sem_env v :=
  write (implode (lit "bvi_tmc_subst")) bvi_tmc_subst_v
    (write (implode (lit "bvi_tmc_substs")) bvi_tmc_substs_v from_bvlProg_env_119)

/- HOL4: bvl_to_bvi_compile_int_v =
  Closure (merge_env from_bvlProg_env_120 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op_1»)))
       [If
          (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-268435457)); Var (Short «v1»)])
             (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 268435457)]))
          (Con (SOME (Long «explorerProg» (Short «Intop»)))
             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v1»)]])
          (Con (SOME (Long «explorerProg» (Short «Blockop»)))
             [Con (SOME (Long «explorerProg» (Short «Build»)))
                [Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]);
        Con (SOME (Short «[]»)) []]) -/
def bvl_to_bvi_compile_int_v : v :=
  Closure (merge_env from_bvlProg_env_120 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
      [If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 268435457)), Ident («namespace».Short (implode (lit "v1")))])
            (App (Test (Compare Leq) IntT)
              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 268435457))]))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Ident («namespace».Short (implode (lit "v1")))]])
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        Con (some («namespace».Short (implode (lit "[]")))) []])

end from_bvlProg
