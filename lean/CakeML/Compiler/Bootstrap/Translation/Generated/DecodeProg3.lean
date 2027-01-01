import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace decodeProg
open HOL
open ast (App Arith CharT Compare Con FromTo Fun Ident If Implode IntLit IntT Let Lit Lt Mat Opapp Pcon Pvar RoundDown Test W64 W8 WordT arith div_round exp op opb pat prim_type test word_size)
open inferProg (inferProg_env_104)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM)
open mlstring (implode mlstring)
open num_tree_enc_dec (num_tree)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)

/- HOL4: bvi_exp_dec'_v =
  Recclosure (merge_env decodeProg_env_96 (merge_env inferProg_env_104 init_env))
    [(«bvi_exp_dec'»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v9»; Pvar «v8»],
          If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)])
            (Con (SOME (Long «explorerProg» (Short «Var_2»)))
               [App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]]])
            (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 1)])
               (Con (SOME (Long «explorerProg» (Short «If_3»)))
                  [App Opapp
                     [Var (Short «bvi_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]];
                   App Opapp
                     [Var (Short «bvi_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]];
                   App Opapp
                     [Var (Short «bvi_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v8»)]]])
               (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 2)])
                  (Con (SOME (Long «explorerProg» (Short «Let_2»)))
                     [App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v1»)])];
                         App Opapp
                           [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]]];
                      App Opapp
                        [Var (Short «bvi_exp_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]]])
                  (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 3)])
                     (Con (SOME (Long «explorerProg» (Short «Raise_3»)))
                        [App Opapp
                           [Var (Short «bvi_exp_dec'»);
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]]])
                     (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 4)])
                        (Con (SOME (Long «explorerProg» (Short «Tick_3»)))
                           [App Opapp
                              [Var (Short «bvi_exp_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]]])
                        (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 5)])
                           (Con (SOME (Long «explorerProg» (Short «Call_3»)))
                              [App Opapp
                                 [Var (Short «num_dec'»);
                                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]];
                               Mat
                                 (App Opapp
                                    [App Opapp [Var (Short «option_dec'»); Var (Short «id»)];
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                   Con (SOME (Short «Some»)) [App Opapp [Var (Short «num_dec'»); Var (Short «v2»)]])];
                               App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v3» (App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v3»)])];
                                  App Opapp
                                    [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v8»)]]];
                               Mat
                                 (App Opapp
                                    [App Opapp [Var (Short «option_dec'»); Var (Short «id»)];
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v8»)]])
                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                  (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                   Con (SOME (Short «Some»)) [App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v4»)]])]])
                           (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 6)])
                              (Con (SOME (Long «explorerProg» (Short «Force_2»)))
                                 [App Opapp
                                    [Var (Short «num_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]];
                                  App Opapp
                                    [Var (Short «num_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]]])
                              (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 7)])
                                 (Con (SOME (Long «explorerProg» (Short «Op_1»)))
                                    [App Opapp
                                       [Var (Short «closlang_op_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]];
                                     App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «map»));
                                           Fun «v5» (App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v5»)])];
                                        App Opapp
                                          [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]]]])
                                 (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 8)])
                                    (Con (SOME (Long «explorerProg» (Short «Letcall»)))
                                       [App Opapp
                                          [Var (Short «num_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]];
                                        App Opapp
                                          [Var (Short «num_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v8»)]];
                                        App Opapp
                                          [Var (Short «num_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v8»)]];
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «map»));
                                              Fun «v6» (App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v6»)])];
                                           App Opapp
                                             [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v8»)]]];
                                        App Opapp
                                          [Var (Short «bvi_exp_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 4)]; Var (Short «v8»)]]])
                                    (Con (SOME (Long «explorerProg» (Short «Return_2»)))
                                       [App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «map»));
                                              Fun «v7» (App Opapp [Var (Short «bvi_exp_dec'»); Var (Short «v7»)])];
                                           App Opapp
                                             [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v8»)]]]]))))))))))])]
    «bvi_exp_dec'» -/
def bvi_exp_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_96 (merge_env inferProg_env_104 init_env))
    [(implode (lit "bvi_exp_dec'"), implode (lit "v10"),
        Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v8")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v8")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v8")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                              Ident («namespace».Short (implode (lit "v8")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v1"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                      Ident («namespace».Short (implode (lit "v1")))])],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                    Ident («namespace».Short (implode (lit "id")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v8")))]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v8")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 3))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_3")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v8")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 4))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_3")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v8")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 5))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_3")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "num_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v8")))]],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "option_dec'"))),
                                        Ident («namespace».Short (implode (lit "id")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Ident («namespace».Short (implode (lit "v8")))]])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "num_dec'"))),
                                            Ident («namespace».Short (implode (lit "v2")))]])],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v3"))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                            Ident («namespace».Short (implode (lit "v3")))])],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                          Ident («namespace».Short (implode (lit "id")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v8")))]]],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "option_dec'"))),
                                        Ident («namespace».Short (implode (lit "id")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 3))],
                                        Ident («namespace».Short (implode (lit "v8")))]])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                            Ident («namespace».Short (implode (lit "v4")))]])]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 6))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_2")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v8")))]],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Ident («namespace».Short (implode (lit "v8")))]]])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 7))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "closlang_op_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v8")))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v5"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                                Ident («namespace».Short (implode (lit "v5")))])],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                              Ident («namespace».Short (implode (lit "id")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v8")))]]]])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 8))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Letcall")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v8")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 1))],
                                            Ident («namespace».Short (implode (lit "v8")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v8")))]],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v6"))
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                                  Ident («namespace».Short (implode (lit "v6")))])],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                Ident («namespace».Short (implode (lit "id")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "nth_2"))),
                                                    Lit (IntLit (int_of_num 3))],
                                                Ident («namespace».Short (implode (lit "v8")))]]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 4))],
                                            Ident («namespace».Short (implode (lit "v8")))]]])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Return_2")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v7"))
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_exp_dec'"))),
                                                  Ident («namespace».Short (implode (lit "v7")))])],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                Ident («namespace».Short (implode (lit "id")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "nth_2"))),
                                                    Lit (IntLit (int_of_num 0))],
                                                Ident («namespace».Short (implode (lit "v8")))]]]]))))))))))])]
    (implode (lit "bvi_exp_dec'"))

/- HOL4: decodeProg_env_97 = write «bvi_exp_dec'» bvi_exp_dec'_v decodeProg_env_96 -/
def decodeProg_env_97 : sem_env v := write (implode (lit "bvi_exp_dec'")) bvi_exp_dec'_v decodeProg_env_96

/- HOL4: bvl_exp_dec_v =
  Closure (merge_env decodeProg_env_97 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «bvl_exp_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def bvl_exp_dec_v : v :=
  Closure (merge_env decodeProg_env_97 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "bvl_exp_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_98 = write «bvl_exp_dec» bvl_exp_dec_v decodeProg_env_97 -/
def decodeProg_env_98 : sem_env v := write (implode (lit "bvl_exp_dec")) bvl_exp_dec_v decodeProg_env_97

/- HOL4: bvi_exp_dec_v =
  Closure (merge_env decodeProg_env_98 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «bvi_exp_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def bvi_exp_dec_v : v :=
  Closure (merge_env decodeProg_env_98 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "bvi_exp_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_99 = write «bvi_exp_dec» bvi_exp_dec_v decodeProg_env_98 -/
def decodeProg_env_99 : sem_env v := write (implode (lit "bvi_exp_dec")) bvi_exp_dec_v decodeProg_env_98

/- HOL4: bvl_to_bvi_config_dec_v =
  Closure (merge_env decodeProg_env_99 (merge_env inferProg_env_104 init_env)) «v20»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v19»
                (Mat (Var (Short «v19»))
                   [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                     Mat (Var (Short «v17»))
                       [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                         Mat (Var (Short «v15»))
                           [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                             Mat (Var (Short «v13»))
                               [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                 Mat (Var (Short «v11»))
                                   [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                     Mat (Var (Short «v9»))
                                       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                         Mat (Var (Short «v7»))
                                           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                             Mat (Var (Short «v5»))
                                               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                 Mat (Var (Short «v3»))
                                                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                     Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_5»)))
                                                       [Var (Short «v18»); Var (Short «v16»); Var (Short «v14»);
                                                        Var (Short «v12»); Var (Short «v10»); Var (Short «v8»);
                                                        Var (Short «v6»); Var (Short «v4»); Var (Short «v2»);
                                                        Var (Short «v1»)])])])])])])])])])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                       App Opapp
                         [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                          App Opapp
                            [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                             App Opapp
                               [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                App Opapp
                                  [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «prod_dec»);
                                         App Opapp
                                           [Var (Short «spt_dec»);
                                            App Opapp
                                              [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                                               Var (Short «bvl_exp_dec»)]]];
                                      App Opapp
                                        [Var (Short «spt_dec»);
                                         App Opapp
                                           [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                                            Var (Short «bvi_exp_dec»)]]]]]]]]]]]; Var (Short «v20»)]]) -/
def bvl_to_bvi_config_dec_v : v :=
  Closure (merge_env decodeProg_env_99 (merge_env inferProg_env_104 init_env)) (implode (lit "v20"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v19"))
                  (Mat (Ident («namespace».Short (implode (lit "v19"))))
                    [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                        Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              Mat (Ident («namespace».Short (implode (lit "v15"))))
                                [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                          Mat (Ident («namespace».Short (implode (lit "v11"))))
                                            [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                  [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v4")),
                                                                      Pvar (implode (lit "v3"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v2")),
                                                                            Pvar (implode (lit "v1"))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Recordtypeconfig_5")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v18"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v16"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v14"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v12"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v10"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v8"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v6"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v4"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v2"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "v1")))])])])])])])])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "bool_dec")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                                            Ident («namespace».Short (implode (lit "bool_dec")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                Ident («namespace».Short (implode (lit "bool_dec")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "spt_dec"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                                                            Ident («namespace».Short (implode (lit "bvl_exp_dec")))]]],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "spt_dec"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                                                        Ident
                                                          («namespace».Short (implode (lit "bvi_exp_dec")))]]]]]]]]]]],
            Ident («namespace».Short (implode (lit "v20")))]])

/- HOL4: decodeProg_env_100 = write «bvl_to_bvi_config_dec» bvl_to_bvi_config_dec_v decodeProg_env_99 -/
def decodeProg_env_100 : sem_env v :=
  write (implode (lit "bvl_to_bvi_config_dec")) bvl_to_bvi_config_dec_v decodeProg_env_99

/- HOL4: closlang_exp_dec'_v =
  Recclosure (merge_env decodeProg_env_100 (merge_env inferProg_env_104 init_env))
    [(«closlang_exp_dec'»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v7»; Pvar «v6»],
          If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
            (Con (SOME (Long «explorerProg» (Short «Var_3»)))
               [App Opapp
                  [Var (Short «backend_common_tra_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]]])
            (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 1)])
               (Con (SOME (Long «explorerProg» (Short «If_4»)))
                  [App Opapp
                     [Var (Short «backend_common_tra_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                   App Opapp
                     [Var (Short «closlang_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                   App Opapp
                     [Var (Short «closlang_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]];
                   App Opapp
                     [Var (Short «closlang_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v6»)]]])
               (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 2)])
                  (Con (SOME (Long «explorerProg» (Short «Let_3»)))
                     [App Opapp
                        [Var (Short «backend_common_tra_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «closlang_exp_dec'»); Var (Short «v1»)])];
                         App Opapp
                           [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]]];
                      App Opapp
                        [Var (Short «closlang_exp_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]]])
                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 3)])
                     (Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                        [App Opapp
                           [Var (Short «backend_common_tra_dec'»);
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                         App Opapp
                           [Var (Short «closlang_exp_dec'»);
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]]])
                     (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 4)])
                        (Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                           [App Opapp
                              [Var (Short «backend_common_tra_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                            App Opapp
                              [Var (Short «closlang_exp_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                            App Opapp
                              [Var (Short «closlang_exp_dec'»);
                               App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]]])
                        (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 5)])
                           (Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                              [App Opapp
                                 [Var (Short «backend_common_tra_dec'»);
                                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                               App Opapp
                                 [Var (Short «closlang_exp_dec'»);
                                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]]])
                           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 6)])
                              (Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                 [App Opapp
                                    [Var (Short «backend_common_tra_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                                  App Opapp
                                    [Var (Short «num_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                                  App Opapp
                                    [Var (Short «num_dec'»);
                                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]];
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Fun «v2» (App Opapp [Var (Short «closlang_exp_dec'»); Var (Short «v2»)])];
                                     App Opapp
                                       [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v6»)]]]])
                              (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 7)])
                                 (Con (SOME (Long «explorerProg» (Short «App_1»)))
                                    [App Opapp
                                       [Var (Short «backend_common_tra_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                                     App Opapp
                                       [App Opapp [Var (Short «option_dec'»); Var (Short «num_dec'»)];
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                                     App Opapp
                                       [Var (Short «closlang_exp_dec'»);
                                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]];
                                     App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «map»));
                                           Fun «v3» (App Opapp [Var (Short «closlang_exp_dec'»); Var (Short «v3»)])];
                                        App Opapp
                                          [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v6»)]]]])
                                 (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 8)])
                                    (Con (SOME (Long «explorerProg» (Short «Fn»)))
                                       [App Opapp
                                          [Var (Short «mlstring_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                                        App Opapp
                                          [App Opapp [Var (Short «option_dec'»); Var (Short «num_dec'»)];
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                                        App Opapp
                                          [App Opapp
                                             [Var (Short «option_dec'»);
                                              App Opapp [Var (Short «list_dec'_3»); Var (Short «num_dec'»)]];
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]];
                                        App Opapp
                                          [Var (Short «num_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v6»)]];
                                        App Opapp
                                          [Var (Short «closlang_exp_dec'»);
                                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 4)]; Var (Short «v6»)]]])
                                    (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 9)])
                                       (Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                          [App Opapp
                                             [App Opapp [Var (Long «List» (Short «map»)); Var (Short «mlstring_dec'»)];
                                              App Opapp
                                                [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                                 App Opapp
                                                   [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]]];
                                           App Opapp
                                             [App Opapp [Var (Short «option_dec'»); Var (Short «num_dec'»)];
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                                           App Opapp
                                             [App Opapp
                                                [Var (Short «option_dec'»);
                                                 App Opapp [Var (Short «list_dec'_3»); Var (Short «num_dec'»)]];
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]];
                                           App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «map»));
                                                 Fun «v4»
                                                   (Con NONE
                                                      [App Opapp
                                                         [Var (Short «num_dec'»);
                                                          App Opapp
                                                            [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                             App Opapp
                                                               [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                                                Var (Short «v4»)]]];
                                                       App Opapp
                                                         [Var (Short «closlang_exp_dec'»);
                                                          App Opapp
                                                            [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)];
                                                             App Opapp
                                                               [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                                                Var (Short «v4»)]]]])];
                                              App Opapp
                                                [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                                 App Opapp
                                                   [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v6»)]]];
                                           App Opapp
                                             [Var (Short «closlang_exp_dec'»);
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 4)]; Var (Short «v6»)]]])
                                       (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                          [App Opapp
                                             [Var (Short «backend_common_tra_dec'»);
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v6»)]];
                                           App Opapp
                                             [Var (Short «closlang_op_dec'»);
                                              App Opapp
                                                [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v6»)]];
                                           App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «map»));
                                                 Fun «v5»
                                                   (App Opapp [Var (Short «closlang_exp_dec'»); Var (Short «v5»)])];
                                              App Opapp
                                                [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                                                 App Opapp
                                                   [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v6»)]]]])))))))))))])]
    «closlang_exp_dec'» -/
def closlang_exp_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_100 (merge_env inferProg_env_104 init_env))
    [(implode (lit "closlang_exp_dec'"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v6")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v6")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 3))],
                              Ident («namespace».Short (implode (lit "v6")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v6")))]],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v1"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                      Ident («namespace».Short (implode (lit "v1")))])],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                    Ident («namespace».Short (implode (lit "id")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                    Ident («namespace».Short (implode (lit "v6")))]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                                Ident («namespace».Short (implode (lit "v6")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 3))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_4")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                  Ident («namespace».Short (implode (lit "v6")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 4))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Handle_2")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                                    Ident («namespace».Short (implode (lit "v6")))]]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 5))])
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "nth_2"))),
                                          Lit (IntLit (int_of_num 1))],
                                      Ident («namespace».Short (implode (lit "v6")))]]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 6))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_4")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "num_dec'"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "nth_2"))),
                                            Lit (IntLit (int_of_num 2))],
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v2"))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                              Ident («namespace».Short (implode (lit "v2")))])],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                            Ident («namespace».Short (implode (lit "id")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 3))],
                                            Ident («namespace».Short (implode (lit "v6")))]]]])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 7))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "option_dec'"))),
                                          Ident («namespace».Short (implode (lit "num_dec'")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "nth_2"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v3"))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                                Ident («namespace».Short (implode (lit "v3")))])],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                              Ident («namespace».Short (implode (lit "id")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 3))],
                                              Ident («namespace».Short (implode (lit "v6")))]]]])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 8))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fn")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v6")))]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "option_dec'"))),
                                            Ident («namespace».Short (implode (lit "num_dec'")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 1))],
                                            Ident («namespace».Short (implode (lit "v6")))]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "option_dec'"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                Ident («namespace».Short (implode (lit "num_dec'")))]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v6")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 3))],
                                            Ident («namespace».Short (implode (lit "v6")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                Lit (IntLit (int_of_num 4))],
                                            Ident («namespace».Short (implode (lit "v6")))]]])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 9))])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Letrec_1")))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "mlstring_dec'")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                  Ident («namespace».Short (implode (lit "id")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "nth_2"))),
                                                      Lit (IntLit (int_of_num 0))],
                                                  Ident («namespace».Short (implode (lit "v6")))]]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "option_dec'"))),
                                              Ident («namespace».Short (implode (lit "num_dec'")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "option_dec'"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                  Ident («namespace».Short (implode (lit "num_dec'")))]],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 2))],
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v4"))
                                                (Con none
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                                Lit (IntLit (int_of_num 0))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "list_dec'_3"))),
                                                                    Ident («namespace».Short (implode (lit "id")))],
                                                                Ident («namespace».Short (implode (lit "v4")))]]],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "nth_2"))),
                                                                Lit (IntLit (int_of_num 1))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "list_dec'_3"))),
                                                                    Ident («namespace».Short (implode (lit "id")))],
                                                                Ident («namespace».Short (implode (lit "v4")))]]]])],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                  Ident («namespace».Short (implode (lit "id")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "nth_2"))),
                                                      Lit (IntLit (int_of_num 3))],
                                                  Ident («namespace».Short (implode (lit "v6")))]]],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 4))],
                                              Ident («namespace».Short (implode (lit "v6")))]]])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_2")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 0))],
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "closlang_op_dec'"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "nth_2"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v5"))
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                                                    Ident («namespace».Short (implode (lit "v5")))])],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                                  Ident («namespace».Short (implode (lit "id")))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "nth_2"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  Ident («namespace».Short (implode (lit "v6")))]]]])))))))))))])]
    (implode (lit "closlang_exp_dec'"))

/- HOL4: decodeProg_env_101 = write «closlang_exp_dec'» closlang_exp_dec'_v decodeProg_env_100 -/
def decodeProg_env_101 : sem_env v :=
  write (implode (lit "closlang_exp_dec'")) closlang_exp_dec'_v decodeProg_env_100

/- HOL4: clos_known_val_approx_dec'_v =
  Recclosure (merge_env decodeProg_env_101 (merge_env inferProg_env_104 init_env))
    [(«clos_known_val_approx_dec'»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»],
          If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
            (Con (SOME (Long «from_labProg» (Short «Closnoinline»)))
               [App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v2»)]];
                App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v2»)]]])
            (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 1)])
               (Con (SOME (Long «from_labProg» (Short «Clos»)))
                  [App Opapp
                     [Var (Short «num_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v2»)]];
                   App Opapp
                     [Var (Short «num_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v2»)]];
                   App Opapp
                     [Var (Short «closlang_exp_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v2»)]];
                   App Opapp
                     [Var (Short «num_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v2»)]]])
               (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 2)])
                  (Con (SOME (Long «from_labProg» (Short «Tuple»)))
                     [App Opapp
                        [Var (Short «num_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v2»)]];
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «clos_known_val_approx_dec'»); Var (Short «v1»)])];
                         App Opapp
                           [App Opapp [Var (Short «list_dec'_3»); Var (Short «id»)];
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v2»)]]]])
                  (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 3)])
                     (Con (SOME (Long «from_labProg» (Short «Int»)))
                        [App Opapp
                           [Var (Short «int_dec'_1»);
                            App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v2»)]]])
                     (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 4)])
                        (Con (SOME (Long «from_labProg» (Short «Other»))) [])
                        (Con (SOME (Long «from_labProg» (Short «Impossible»))) []))))))])] «clos_known_val_approx_dec'» -/
def clos_known_val_approx_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_101 (merge_env inferProg_env_104 init_env))
    [(implode (lit "clos_known_val_approx_dec'"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Closnoinline")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v2")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Clos")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "num_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "num_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "closlang_exp_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "num_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 3))],
                              Ident («namespace».Short (implode (lit "v2")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Tuple")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "num_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v2")))]],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v1"))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_known_val_approx_dec'"))),
                                      Ident («namespace».Short (implode (lit "v1")))])],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'_3"))),
                                    Ident («namespace».Short (implode (lit "id")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                    Ident («namespace».Short (implode (lit "v2")))]]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 3))])
                      (Con
                        (some
                          («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Int")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "int_dec'_1"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                  Ident («namespace».Short (implode (lit "v2")))]]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 4))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Impossible")))))
                          []))))))])]
    (implode (lit "clos_known_val_approx_dec'"))

/- HOL4: decodeProg_env_102 = write «clos_known_val_approx_dec'» clos_known_val_approx_dec'_v decodeProg_env_101 -/
def decodeProg_env_102 : sem_env v :=
  write (implode (lit "clos_known_val_approx_dec'")) clos_known_val_approx_dec'_v decodeProg_env_101

/- HOL4: clos_known_val_approx_dec_v =
  Closure (merge_env decodeProg_env_102 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «clos_known_val_approx_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def clos_known_val_approx_dec_v : v :=
  Closure (merge_env decodeProg_env_102 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "clos_known_val_approx_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_103 = write «clos_known_val_approx_dec» clos_known_val_approx_dec_v decodeProg_env_102 -/
def decodeProg_env_103 : sem_env v :=
  write (implode (lit "clos_known_val_approx_dec")) clos_known_val_approx_dec_v decodeProg_env_102

/- HOL4: clos_known_config_dec_v =
  Closure (merge_env decodeProg_env_103 (merge_env inferProg_env_104 init_env)) «v8»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v7»
                (Mat (Var (Short «v7»))
                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                     Mat (Var (Short «v5»))
                       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                         Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_3»)))
                               [Var (Short «v6»); Var (Short «v4»); Var (Short «v2»); Var (Short «v1»)])])])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                    App Opapp [Var (Short «spt_dec»); Var (Short «clos_known_val_approx_dec»)]]]]; Var (Short «v8»)]]) -/
def clos_known_config_dec_v : v :=
  Closure (merge_env decodeProg_env_103 (merge_env inferProg_env_104 init_env)) (implode (lit "v8"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v7"))
                  (Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Recordtypeconfig_3")))))
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v1")))])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "spt_dec"))),
                            Ident («namespace».Short (implode (lit "clos_known_val_approx_dec")))]]]],
            Ident («namespace».Short (implode (lit "v8")))]])

/- HOL4: decodeProg_env_104 = write «clos_known_config_dec» clos_known_config_dec_v decodeProg_env_103 -/
def decodeProg_env_104 : sem_env v :=
  write (implode (lit "clos_known_config_dec")) clos_known_config_dec_v decodeProg_env_103

/- HOL4: closlang_exp_dec_v =
  Closure (merge_env decodeProg_env_104 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «closlang_exp_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def closlang_exp_dec_v : v :=
  Closure (merge_env decodeProg_env_104 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "closlang_exp_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_105 = write «closlang_exp_dec» closlang_exp_dec_v decodeProg_env_104 -/
def decodeProg_env_105 : sem_env v :=
  write (implode (lit "closlang_exp_dec")) closlang_exp_dec_v decodeProg_env_104

/- HOL4: clos_to_bvl_config_dec_v =
  Closure (merge_env decodeProg_env_105 (merge_env inferProg_env_104 init_env)) «v17»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v16»
                (Mat (Var (Short «v16»))
                   [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                     Mat (Var (Short «v14»))
                       [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                         Mat (Var (Short «v12»))
                           [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                             Mat (Var (Short «v10»))
                               [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                 Mat (Var (Short «v8»))
                                   [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                     Mat (Var (Short «v6»))
                                       [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                         App Opapp
                                           [Mat (Var (Short «v5»))
                                              [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                Fun «v1»
                                                  (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_4»)))
                                                     [Var (Short «v15»); Var (Short «v13»); Var (Short «v11»);
                                                      Var (Short «v9»); Var (Short «v7»);
                                                      Con NONE [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)]))];
                                            Var (Short «v4»)])])])])])])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                    App Opapp
                      [App Opapp
                         [Var (Short «prod_dec»);
                          App Opapp [Var (Short «option_dec»); Var (Short «clos_known_config_dec»)]];
                       App Opapp
                         [App Opapp [Var (Short «prod_dec»); Var (Short «bool_dec»)];
                          App Opapp
                            [App Opapp
                               [Var (Short «prod_dec»);
                                App Opapp
                                  [App Opapp
                                     [Var (Short «prod_dec»); App Opapp [Var (Short «spt_dec»); Var (Short «unit_dec»)]];
                                   App Opapp
                                     [Var (Short «list_dec_1»);
                                      App Opapp
                                        [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                                         App Opapp
                                           [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                                            Var (Short «closlang_exp_dec»)]]]]]; Var (Short «num_dec_1»)]]]]]];
           Var (Short «v17»)]]) -/
def clos_to_bvl_config_dec_v : v :=
  Closure (merge_env decodeProg_env_105 (merge_env inferProg_env_104 init_env)) (implode (lit "v17"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v16"))
                  (Mat (Ident («namespace».Short (implode (lit "v16"))))
                    [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                        Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Mat (Ident («namespace».Short (implode (lit "v12"))))
                                [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                      App Opapp
                                                        [Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v3")),
                                                                    Pvar (implode (lit "v2"))],
                                                                Fun (implode (lit "v1"))
                                                                  (Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Recordtypeconfig_4")))))
                                                                    [Ident («namespace».Short (implode (lit "v15"))),
                                                                      Ident («namespace».Short (implode (lit "v13"))),
                                                                      Ident («namespace».Short (implode (lit "v11"))),
                                                                      Ident («namespace».Short (implode (lit "v9"))),
                                                                      Ident («namespace».Short (implode (lit "v7"))),
                                                                      Con none
                                                                        [Ident («namespace».Short (implode (lit "v3"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v1")))]))],
                                                          Ident («namespace».Short (implode (lit "v4")))])])])])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "bool_dec")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "option_dec"))),
                                    Ident («namespace».Short (implode (lit "clos_known_config_dec")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "bool_dec")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "spt_dec"))),
                                                    Ident («namespace».Short (implode (lit "unit_dec")))]],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                                                        Ident
                                                          («namespace».Short (implode (lit "closlang_exp_dec")))]]]]],
                                    Ident («namespace».Short (implode (lit "num_dec_1")))]]]]]],
            Ident («namespace».Short (implode (lit "v17")))]])

/- HOL4: decodeProg_env_106 = write «clos_to_bvl_config_dec» clos_to_bvl_config_dec_v decodeProg_env_105 -/
def decodeProg_env_106 : sem_env v :=
  write (implode (lit "clos_to_bvl_config_dec")) clos_to_bvl_config_dec_v decodeProg_env_105

/- HOL4: ffi_shmem_op_dec'_v =
  Closure (merge_env decodeProg_env_106 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «Mappedread»))) [])
           (Con (SOME (Long «from_labProg» (Short «Mappedwrite»))) []))]) -/
def ffi_shmem_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_106 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con
              (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Mappedread")))))
              [])
            (Con
              (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Mappedwrite")))))
              []))])

/- HOL4: decodeProg_env_107 = write «ffi_shmem_op_dec'» ffi_shmem_op_dec'_v decodeProg_env_106 -/
def decodeProg_env_107 : sem_env v :=
  write (implode (lit "ffi_shmem_op_dec'")) ffi_shmem_op_dec'_v decodeProg_env_106

/- HOL4: ffi_ffiname_dec'_v =
  Closure (merge_env decodeProg_env_107 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_labProg» (Short «Extcall»)))
              [App Opapp
                 [Var (Short «mlstring_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (Con (SOME (Long «from_labProg» (Short «Sharedmem»)))
              [App Opapp
                 [Var (Short «ffi_shmem_op_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]]))]) -/
def ffi_ffiname_dec'_v : v :=
  Closure (merge_env decodeProg_env_107 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Extcall")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (Con
              (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Sharedmem")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ffi_shmem_op_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]]))])

/- HOL4: decodeProg_env_108 = write «ffi_ffiname_dec'» ffi_ffiname_dec'_v decodeProg_env_107 -/
def decodeProg_env_108 : sem_env v :=
  write (implode (lit "ffi_ffiname_dec'")) ffi_ffiname_dec'_v decodeProg_env_107

/- HOL4: ffi_ffiname_dec_v =
  Closure (merge_env decodeProg_env_108 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «ffi_ffiname_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec_1»)]; Var (Short «v1_x_»)]) -/
def ffi_ffiname_dec_v : v :=
  Closure (merge_env decodeProg_env_108 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "ffi_ffiname_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_109 = write «ffi_ffiname_dec» ffi_ffiname_dec_v decodeProg_env_108 -/
def decodeProg_env_109 : sem_env v :=
  write (implode (lit "ffi_ffiname_dec")) ffi_ffiname_dec_v decodeProg_env_108

/- HOL4: lab_to_target_shmem_info_num_dec_v =
  Closure (merge_env decodeProg_env_109 (merge_env inferProg_env_104 init_env)) «v12»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v11»
                (Mat (Var (Short «v11»))
                   [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                         Mat (Var (Short «v7»))
                           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                             Mat (Var (Short «v5»))
                               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                 Mat (Var (Short «v3»))
                                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                     Con (SOME (Long «from_labProg» (Short «Recordtypeshmem_info_num»)))
                                       [Var (Short «v10»); Var (Short «v8»); Var (Short «v6»); Var (Short «v4»);
                                        Var (Short «v2»); Var (Short «v1»)])])])])])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «word8_dec»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «int_dec»)];
                       App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)]; Var (Short «num_dec_1»)]]]]];
           Var (Short «v12»)]]) -/
def lab_to_target_shmem_info_num_dec_v : v :=
  Closure (merge_env decodeProg_env_109 (merge_env inferProg_env_104 init_env)) (implode (lit "v12"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v11"))
                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                        Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                              Mat (Ident («namespace».Short (implode (lit "v7"))))
                                [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Recordtypeshmem_info_num")))))
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Ident («namespace».Short (implode (lit "v8"))),
                                                    Ident («namespace».Short (implode (lit "v6"))),
                                                    Ident («namespace».Short (implode (lit "v4"))),
                                                    Ident («namespace».Short (implode (lit "v2"))),
                                                    Ident («namespace».Short (implode (lit "v1")))])])])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "word8_dec")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "int_dec")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                                Ident («namespace».Short (implode (lit "num_dec_1")))]]]]],
            Ident («namespace».Short (implode (lit "v12")))]])

/- HOL4: decodeProg_env_110 =
  write «lab_to_target_shmem_info_num_dec» lab_to_target_shmem_info_num_dec_v decodeProg_env_109 -/
def decodeProg_env_110 : sem_env v :=
  write (implode (lit "lab_to_target_shmem_info_num_dec")) lab_to_target_shmem_info_num_dec_v decodeProg_env_109

/- HOL4: lab_to_target_config_dec_v =
  Closure (merge_env decodeProg_env_110 (merge_env inferProg_env_104 init_env)) «v14»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v13»
                (Mat (Var (Short «v13»))
                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                     Mat (Var (Short «v11»))
                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                         Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Mat (Var (Short «v7»))
                               [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                 Mat (Var (Short «v5»))
                                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                     Mat (Var (Short «v3»))
                                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                         Con (SOME (Long «from_labProg» (Short «Recordtypeconfig»)))
                                           [Var (Short «v12»); Var (Short «v10»); Var (Short «v8»); Var (Short «v6»);
                                            Var (Short «v4»); Var (Short «v2»); Var (Short «v1»)])])])])])])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «prod_dec»);
                 App Opapp [Var (Short «spt_dec»); App Opapp [Var (Short «spt_dec»); Var (Short «num_dec_1»)]]];
              App Opapp
                [App Opapp
                   [Var (Short «prod_dec»);
                    App Opapp
                      [Var (Short «list_dec_1»);
                       App Opapp
                         [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)];
                          App Opapp
                            [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)]; Var (Short «num_dec_1»)]]]];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                       App Opapp
                         [App Opapp
                            [Var (Short «prod_dec»);
                             App Opapp
                               [Var (Short «option_dec»);
                                App Opapp [Var (Short «list_dec_1»); Var (Short «ffi_ffiname_dec»)]]];
                          App Opapp
                            [App Opapp
                               [Var (Short «prod_dec»);
                                App Opapp [Var (Short «list_dec_1»); Var (Short «lab_to_target_shmem_info_num_dec»)]];
                             Var (Short «num_dec_1»)]]]]]]; Var (Short «v14»)]]) -/
def lab_to_target_config_dec_v : v :=
  Closure (merge_env decodeProg_env_110 (merge_env inferProg_env_104 init_env)) (implode (lit "v14"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v13"))
                  (Mat (Ident («namespace».Short (implode (lit "v13"))))
                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                        Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          Mat (Ident («namespace».Short (implode (lit "v5"))))
                                            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "Recordtypeconfig")))))
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Ident («namespace».Short (implode (lit "v10"))),
                                                          Ident («namespace».Short (implode (lit "v8"))),
                                                          Ident («namespace».Short (implode (lit "v6"))),
                                                          Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v2"))),
                                                          Ident («namespace».Short (implode (lit "v1")))])])])])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "spt_dec"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "spt_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "list_dec_1"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "mlstring_dec")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                                    Ident («namespace».Short (implode (lit "num_dec_1")))]]]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "num_dec_1")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "option_dec"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                            Ident («namespace».Short (implode (lit "ffi_ffiname_dec")))]]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                            Ident
                                              («namespace».Short (implode (lit "lab_to_target_shmem_info_num_dec")))]],
                                    Ident («namespace».Short (implode (lit "num_dec_1")))]]]]]],
            Ident («namespace».Short (implode (lit "v14")))]])

/- HOL4: decodeProg_env_111 = write «lab_to_target_config_dec» lab_to_target_config_dec_v decodeProg_env_110 -/
def decodeProg_env_111 : sem_env v :=
  write (implode (lit "lab_to_target_config_dec")) lab_to_target_config_dec_v decodeProg_env_110

/- HOL4: backend_config_dec_v =
  Closure (merge_env decodeProg_env_111 (merge_env inferProg_env_104 init_env)) «v22»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v21»
                (Mat (Var (Short «v21»))
                   [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                     Mat (Var (Short «v19»))
                       [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                         Mat (Var (Short «v17»))
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Mat (Var (Short «v15»))
                               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                 Mat (Var (Short «v13»))
                                   [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                     Mat (Var (Short «v11»))
                                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                         Mat (Var (Short «v9»))
                                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                             Mat (Var (Short «v7»))
                                               [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                 Mat (Var (Short «v5»))
                                                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                     Mat (Var (Short «v3»))
                                                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                         Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_10»)))
                                                           [Var (Short «v20»); Var (Short «v18»); Var (Short «v16»);
                                                            Var (Short «v14»); Var (Short «v12»); Var (Short «v10»);
                                                            Var (Short «v8»); Var (Short «v6»); Var (Short «v4»);
                                                            Var (Short «v2»); Var (Short «v1»)])])])])])])])])])])])];
           Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «source_to_flat_config_dec»)];
              App Opapp
                [App Opapp [Var (Short «prod_dec»); Var (Short «clos_to_bvl_config_dec»)];
                 App Opapp
                   [App Opapp [Var (Short «prod_dec»); Var (Short «bvl_to_bvi_config_dec»)];
                    App Opapp
                      [App Opapp [Var (Short «prod_dec»); Var (Short «data_to_word_config_dec»)];
                       App Opapp
                         [App Opapp [Var (Short «prod_dec»); Var (Short «word_to_word_config_dec»)];
                          App Opapp
                            [App Opapp [Var (Short «prod_dec»); Var (Short «word_to_stack_config_dec»)];
                             App Opapp
                               [App Opapp [Var (Short «prod_dec»); Var (Short «stack_to_lab_config_dec»)];
                                App Opapp
                                  [App Opapp [Var (Short «prod_dec»); Var (Short «lab_to_target_config_dec»)];
                                   App Opapp
                                     [App Opapp
                                        [Var (Short «prod_dec»);
                                         App Opapp
                                           [Var (Short «list_dec_1»);
                                            App Opapp
                                              [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)];
                                               App Opapp
                                                 [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
                                                  Var (Short «num_dec_1»)]]]];
                                      App Opapp
                                        [App Opapp [Var (Short «prod_dec»); Var (Short «preslang_tap_config_dec»)];
                                         App Opapp [Var (Short «list_dec_1»); Var (Short «mlstring_dec»)]]]]]]]]]]];
           Var (Short «v22»)]]) -/
def backend_config_dec_v : v :=
  Closure (merge_env decodeProg_env_111 (merge_env inferProg_env_104 init_env)) (implode (lit "v22"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v21"))
                  (Mat (Ident («namespace».Short (implode (lit "v21"))))
                    [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                        Mat (Ident («namespace».Short (implode (lit "v19"))))
                          [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                              Mat (Ident («namespace».Short (implode (lit "v17"))))
                                [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                    Mat (Ident («namespace».Short (implode (lit "v15"))))
                                      [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                          Mat (Ident («namespace».Short (implode (lit "v13"))))
                                            [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                                Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v9"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v6")),
                                                                      Pvar (implode (lit "v5"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v4")),
                                                                            Pvar (implode (lit "v3"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v3"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v2")),
                                                                                  Pvar (implode (lit "v1"))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "Recordtypeconfig_10")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v20"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v18"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v16"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v14"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v12"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v10"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v8"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "v1")))])])])])])])])])])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "source_to_flat_config_dec")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "clos_to_bvl_config_dec")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "bvl_to_bvi_config_dec")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "data_to_word_config_dec")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                    Ident («namespace».Short (implode (lit "word_to_word_config_dec")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                        Ident («namespace».Short (implode (lit "word_to_stack_config_dec")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                                            Ident («namespace».Short (implode (lit "stack_to_lab_config_dec")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                Ident («namespace».Short (implode (lit "lab_to_target_config_dec")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "mlstring_dec")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                                    Ident
                                                                      («namespace».Short (implode (lit "num_dec_1")))],
                                                                Ident
                                                                  («namespace».Short (implode (lit "num_dec_1")))]]]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "preslang_tap_config_dec")))],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                                                        Ident
                                                          («namespace».Short (implode (lit "mlstring_dec")))]]]]]]]]]]],
            Ident («namespace».Short (implode (lit "v22")))]])

/- HOL4: decodeProg_env_112 = write «backend_config_dec» backend_config_dec_v decodeProg_env_111 -/
def decodeProg_env_112 : sem_env v :=
  write (implode (lit "backend_config_dec")) backend_config_dec_v decodeProg_env_111

/- HOL4: decode_backend_config_v =
  Closure (merge_env decodeProg_env_112 (merge_env inferProg_env_104 init_env)) «v1»
    (App Opapp
       [Var (Short «fst»);
        App Opapp [Var (Short «backend_config_dec»); App Opapp [Var (Short «chars_to_nums»); Var (Short «v1»)]]]) -/
def decode_backend_config_v : v :=
  Closure (merge_env decodeProg_env_112 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "fst"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "backend_config_dec"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "chars_to_nums"))),
                Ident («namespace».Short (implode (lit "v1")))]]])

/- HOL4: decodeProg_env_113 = write «decode_backend_config» decode_backend_config_v decodeProg_env_112 -/
def decodeProg_env_113 : sem_env v :=
  write (implode (lit "decode_backend_config")) decode_backend_config_v decodeProg_env_112

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    NUM_TREE_ENC_DEC_NUM_TREE_TYPE (Tree x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Tree» 182 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧
      LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE x_1_x1_2_ v1_2 -/
def NUM_TREE_ENC_DEC_NUM_TREE_TYPE : num_tree → semanticPrimitives.v → Prop
  | num_tree.Tree x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Tree")) 182 0)) [v1_1, v1_2] ∧
        NUM x_2_x1_1_ v1_1 ∧ LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE x_1_x1_2_ v1_2

/- HOL4: decodeProg_env_114 = write_mod «decodeProg» decodeProg_env_113 inferProg_env_104 -/
def decodeProg_env_114 : sem_env v :=
  write_mod (implode (lit "decodeProg")) decodeProg_env_113 inferProg_env_104

end decodeProg
